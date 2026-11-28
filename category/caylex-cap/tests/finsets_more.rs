//! The algorithms of `FinSets` against the first version of each (kept
//! below in `old`, the same code through the public accessors of
//! `FinMap` and with `FinMap::new` for `FinMap::raw`) on random inputs, and
//! against the universal properties (`caylex_cap::check`) on edge cases:
//! empty sets, empty and one-map families, maps into 1, ranges much larger
//! than the maps (the sorting paths), test objects large enough for the
//! tabulated universal morphisms, and inputs the first version mishandled.
use caylex_cap::limits::derived;
use caylex_cap::structure::cartesian_uncurry;
use caylex_cap::{
    CartesianClosed, Category, Cone, Error, FinMap, FinSets, FiniteHomSets, HasCoequalizers,
    HasCoproducts, HasDirectProducts, HasEqualizers, HasFiberProducts, HasImages, HasLifts,
    HasPushouts, HasSubobjectClassifier, IsomorphismTests, check,
};

const LIMIT: usize = 1 << 16;

struct Rng(u64);
impl Rng {
    fn below(&mut self, n: usize) -> u32 {
        self.0 = self
            .0
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        ((self.0 >> 33) % n.max(1) as u64) as u32
    }
    fn size(&mut self, below: usize) -> usize {
        self.below(below) as usize
    }
    /// A random map, or `None` if there is none (`range = 0 < source`).
    fn map(&mut self, source: usize, range: usize) -> Option<FinMap> {
        if range == 0 && source > 0 {
            return None;
        }
        Some(
            FinMap::new(
                source,
                range,
                (0..source).map(|_| self.below(range)).collect(),
            )
            .unwrap(),
        )
    }
    /// A random map whose values are mostly among a few.
    fn clustered(&mut self, source: usize, range: usize, values: usize) -> FinMap {
        let pool: Vec<u32> = (0..values.max(1)).map(|_| self.below(range)).collect();
        FinMap::new(
            source,
            range,
            (0..source).map(|_| pool[self.size(pool.len())]).collect(),
        )
        .unwrap()
    }
}

/// The first version of the algorithms, for comparison.
mod old {
    use caylex_cap::{Cone, Error, FinMap, ImageFactorization, Result};

    const MAX_SIZE: usize = u32::MAX as usize;
    type C = Cone<usize, FinMap>;

    fn raw(source: usize, range: usize, images: Vec<u32>) -> FinMap {
        FinMap::new(source, range, images).unwrap()
    }
    fn product_size(sizes: &[usize]) -> Result<usize> {
        sizes
            .iter()
            .try_fold(1usize, |acc, &n| acc.checked_mul(n))
            .filter(|&n| n <= MAX_SIZE)
            .ok_or(Error::TooLarge)
    }
    fn strides(sizes: &[usize]) -> Vec<usize> {
        let mut strides = vec![1usize; sizes.len()];
        for i in (0..sizes.len().saturating_sub(1)).rev() {
            strides[i] = strides[i + 1] * sizes[i + 1];
        }
        strides
    }
    fn check_len(what: &'static str, expected: usize, actual: usize) -> Result<()> {
        if expected == actual {
            Ok(())
        } else {
            Err(Error::WrongLength {
                what,
                expected,
                actual,
            })
        }
    }
    struct Classes {
        parent: Vec<u32>,
        size: Vec<u32>,
    }
    impl Classes {
        fn new(n: usize) -> Self {
            Self {
                parent: (0..n as u32).collect(),
                size: vec![1; n],
            }
        }
        fn find(&mut self, mut x: u32) -> u32 {
            while self.parent[x as usize] != x {
                let up = self.parent[self.parent[x as usize] as usize];
                self.parent[x as usize] = up;
                x = up;
            }
            x
        }
        fn union(&mut self, a: u32, b: u32) {
            let (a, b) = (self.find(a), self.find(b));
            if a != b {
                let (big, small) = if self.size[a as usize] >= self.size[b as usize] {
                    (a, b)
                } else {
                    (b, a)
                };
                self.parent[small as usize] = big;
                self.size[big as usize] += self.size[small as usize];
            }
        }
        fn number(&mut self) -> (Vec<u32>, Vec<u32>) {
            let n = self.parent.len();
            let mut number = vec![u32::MAX; n];
            let mut class = Vec::with_capacity(n);
            let mut first = Vec::new();
            for x in 0..n as u32 {
                let r = self.find(x) as usize;
                if number[r] == u32::MAX {
                    number[r] = first.len() as u32;
                    first.push(x);
                }
                class.push(number[r]);
            }
            (class, first)
        }
    }

    pub fn morphisms(a: usize, b: usize, limit: usize) -> Result<Vec<FinMap>> {
        let count = (0..a).try_fold(1usize, |acc, _| acc.checked_mul(b));
        match count {
            Some(0) => return Ok(Vec::new()),
            Some(count) if count <= limit => {}
            _ => return Err(Error::LimitExceeded { limit }),
        }
        let mut out = Vec::new();
        let mut images = vec![0u32; a];
        loop {
            out.push(raw(a, b, images.clone()));
            let mut i = a;
            loop {
                if i == 0 {
                    return Ok(out);
                }
                i -= 1;
                images[i] += 1;
                if (images[i] as usize) < b {
                    break;
                }
                images[i] = 0;
            }
        }
    }

    pub fn direct_product(factors: &[usize]) -> Result<C> {
        let n = product_size(factors)?;
        let strides = strides(factors);
        let legs = factors
            .iter()
            .zip(&strides)
            .map(|(&m, &s)| raw(n, m, (0..n).map(|x| ((x / s) % m) as u32).collect()))
            .collect();
        Ok(Cone { vertex: n, legs })
    }
    pub fn universal_morphism_into_direct_product(
        product: &C,
        test: usize,
        tau: &[FinMap],
    ) -> Result<FinMap> {
        check_len("test morphisms", product.legs.len(), tau.len())?;
        let factors: Vec<usize> = product.legs.iter().map(|p| p.range()).collect();
        if product_size(&factors)? != product.vertex {
            return Err(Error::NotWellDefined("product cone"));
        }
        if tau
            .iter()
            .zip(&factors)
            .any(|(t, &m)| t.source() != test || t.range() != m)
        {
            return Err(Error::NotACone);
        }
        let strides = strides(&factors);
        let images = (0..test)
            .map(|x| {
                tau.iter()
                    .zip(&strides)
                    .map(|(t, &s)| t.images()[x] as usize * s)
                    .sum::<usize>() as u32
            })
            .collect();
        Ok(raw(test, product.vertex, images))
    }

    pub fn coproduct(cofactors: &[usize]) -> Result<C> {
        let n = cofactors
            .iter()
            .try_fold(0usize, |acc, &m| acc.checked_add(m))
            .filter(|&n| n <= MAX_SIZE)
            .ok_or(Error::TooLarge)?;
        let mut offset = 0u32;
        let legs = cofactors
            .iter()
            .map(|&m| {
                let leg = raw(m, n, (offset..offset + m as u32).collect());
                offset += m as u32;
                leg
            })
            .collect();
        Ok(Cone { vertex: n, legs })
    }
    pub fn universal_morphism_from_coproduct(
        coproduct: &C,
        test: usize,
        tau: &[FinMap],
    ) -> Result<FinMap> {
        check_len("test morphisms", coproduct.legs.len(), tau.len())?;
        if tau
            .iter()
            .zip(&coproduct.legs)
            .any(|(t, i)| t.source() != i.source() || t.range() != test)
        {
            return Err(Error::NotACone);
        }
        let images: Vec<u32> = tau
            .iter()
            .flat_map(|t| t.images().iter().copied())
            .collect();
        check_len("coproduct", coproduct.vertex, images.len())?;
        Ok(raw(coproduct.vertex, test, images))
    }

    fn parallel(morphisms: &[FinMap]) -> Result<(usize, usize)> {
        let first = morphisms.first().ok_or(Error::WrongLength {
            what: "morphisms",
            expected: 1,
            actual: 0,
        })?;
        if morphisms
            .iter()
            .any(|f| f.source() != first.source() || f.range() != first.range())
        {
            return Err(Error::NotParallel);
        }
        Ok((first.source(), first.range()))
    }

    pub fn equalizer(morphisms: &[FinMap]) -> Result<C> {
        let (a, _) = parallel(morphisms)?;
        let (first, rest) = morphisms.split_first().expect("non-empty");
        let embedding: Vec<u32> = (0..a as u32)
            .filter(|&x| rest.iter().all(|f| f.apply(x) == first.apply(x)))
            .collect();
        let e = embedding.len();
        Ok(Cone {
            vertex: e,
            legs: vec![raw(e, a, embedding)],
        })
    }
    pub fn universal_morphism_into_equalizer(
        morphisms: &[FinMap],
        equalizer: &C,
        tau: &FinMap,
    ) -> Result<FinMap> {
        let (a, _) = parallel(morphisms)?;
        let embedding = equalizer
            .legs
            .first()
            .ok_or(Error::NotWellDefined("equalizer cone"))?;
        if tau.range() != a || embedding.range() != a {
            return Err(Error::NotACone);
        }
        let images = tau
            .images()
            .iter()
            .map(|&x| {
                embedding
                    .images()
                    .binary_search(&x)
                    .map(|i| i as u32)
                    .map_err(|_| Error::NotACone)
            })
            .collect::<Result<Vec<_>>>()?;
        Ok(raw(tau.source(), equalizer.vertex, images))
    }

    pub fn coequalizer(morphisms: &[FinMap]) -> Result<C> {
        let (a, b) = parallel(morphisms)?;
        let (first, rest) = morphisms.split_first().expect("non-empty");
        let mut classes = Classes::new(b);
        for x in 0..a as u32 {
            for f in rest {
                classes.union(first.apply(x), f.apply(x));
            }
        }
        let (class, representatives) = classes.number();
        let q = representatives.len();
        Ok(Cone {
            vertex: q,
            legs: vec![raw(b, q, class)],
        })
    }
    pub fn universal_morphism_from_coequalizer(
        morphisms: &[FinMap],
        coequalizer: &C,
        tau: &FinMap,
    ) -> Result<FinMap> {
        let (_, b) = parallel(morphisms)?;
        let projection = coequalizer
            .legs
            .first()
            .ok_or(Error::NotWellDefined("coequalizer cone"))?;
        if tau.source() != b || projection.source() != b {
            return Err(Error::NotACone);
        }
        let mut images = vec![u32::MAX; coequalizer.vertex];
        for (x, &q) in projection.images().iter().enumerate() {
            let slot = &mut images[q as usize];
            if *slot == u32::MAX {
                *slot = tau.images()[x];
            } else if *slot != tau.images()[x] {
                return Err(Error::NotACone);
            }
        }
        if images.contains(&u32::MAX) {
            return Err(Error::NotWellDefined("coequalizer cone"));
        }
        Ok(raw(coequalizer.vertex, tau.range(), images))
    }

    fn common(morphisms: &[FinMap], end: impl Fn(&FinMap) -> usize) -> Result<usize> {
        let first = morphisms.first().ok_or(Error::WrongLength {
            what: "diagram",
            expected: 1,
            actual: 0,
        })?;
        let x = end(first);
        if morphisms.iter().any(|f| end(f) != x) {
            return Err(Error::NotADiagram);
        }
        Ok(x)
    }

    pub fn fiber_product(diagram: &[FinMap]) -> Result<C> {
        let b = common(diagram, |f| f.range())?;
        let k = diagram.len();
        let buckets: Vec<Vec<Vec<u32>>> = diagram[1..]
            .iter()
            .map(|f| {
                let mut bucket = vec![Vec::new(); b];
                for (x, &y) in f.images().iter().enumerate() {
                    bucket[y as usize].push(x as u32);
                }
                bucket
            })
            .collect();
        let mut legs: Vec<Vec<u32>> = vec![Vec::new(); k];
        let mut position = vec![0usize; k.saturating_sub(1)];
        for x in 0..diagram[0].source() as u32 {
            let y = diagram[0].apply(x) as usize;
            let lists: Vec<&[u32]> = buckets.iter().map(|bucket| &bucket[y][..]).collect();
            if lists.iter().any(|l| l.is_empty()) {
                continue;
            }
            position.fill(0);
            'tuples: loop {
                if legs[0].len() >= MAX_SIZE {
                    return Err(Error::TooLarge);
                }
                legs[0].push(x);
                for (i, list) in lists.iter().enumerate() {
                    legs[i + 1].push(list[position[i]]);
                }
                let mut i = lists.len();
                while i > 0 {
                    i -= 1;
                    position[i] += 1;
                    if position[i] < lists[i].len() {
                        continue 'tuples;
                    }
                    position[i] = 0;
                }
                break;
            }
        }
        let p = legs[0].len();
        let legs = legs
            .into_iter()
            .zip(diagram)
            .map(|(images, f)| raw(p, f.source(), images))
            .collect();
        Ok(Cone { vertex: p, legs })
    }
    pub fn universal_morphism_into_fiber_product(
        diagram: &[FinMap],
        fiber_product: &C,
        tau: &[FinMap],
    ) -> Result<FinMap> {
        common(diagram, |f| f.range())?;
        check_len("test morphisms", diagram.len(), tau.len())?;
        check_len(
            "fiber product legs",
            diagram.len(),
            fiber_product.legs.len(),
        )?;
        let test = tau[0].source();
        if tau
            .iter()
            .zip(diagram)
            .any(|(t, f)| t.source() != test || t.range() != f.source())
        {
            return Err(Error::NotACone);
        }
        let p = fiber_product.vertex;
        let legs = &fiber_product.legs;
        let images = (0..test)
            .map(|x| {
                let target: Vec<u32> = tau.iter().map(|t| t.images()[x]).collect();
                let (mut lo, mut hi) = (0usize, p);
                while lo < hi {
                    let mid = lo + (hi - lo) / 2;
                    let here = legs.iter().map(|l| l.images()[mid]);
                    match here.cmp(target.iter().copied()) {
                        std::cmp::Ordering::Less => lo = mid + 1,
                        std::cmp::Ordering::Greater => hi = mid,
                        std::cmp::Ordering::Equal => return Ok(mid as u32),
                    }
                }
                Err(Error::NotACone)
            })
            .collect::<Result<Vec<_>>>()?;
        Ok(raw(test, p, images))
    }

    pub fn pushout(diagram: &[FinMap]) -> Result<C> {
        let a = common(diagram, |f| f.source())?;
        let sizes: Vec<usize> = diagram.iter().map(|f| f.range()).collect();
        let total = sizes
            .iter()
            .try_fold(0usize, |acc, &m| acc.checked_add(m))
            .filter(|&n| n <= MAX_SIZE)
            .ok_or(Error::TooLarge)?;
        let mut offsets = Vec::with_capacity(sizes.len());
        let mut offset = 0u32;
        for &m in &sizes {
            offsets.push(offset);
            offset += m as u32;
        }
        let mut classes = Classes::new(total);
        for x in 0..a as u32 {
            let base = offsets[0] + diagram[0].apply(x);
            for (f, &o) in diagram.iter().zip(&offsets).skip(1) {
                classes.union(base, o + f.apply(x));
            }
        }
        let (class, representatives) = classes.number();
        let q = representatives.len();
        let legs = sizes
            .iter()
            .zip(&offsets)
            .map(|(&m, &o)| raw(m, q, class[o as usize..o as usize + m].to_vec()))
            .collect();
        Ok(Cone { vertex: q, legs })
    }
    pub fn universal_morphism_from_pushout(
        diagram: &[FinMap],
        pushout: &C,
        tau: &[FinMap],
    ) -> Result<FinMap> {
        common(diagram, |f| f.source())?;
        check_len("test morphisms", diagram.len(), tau.len())?;
        check_len("pushout legs", diagram.len(), pushout.legs.len())?;
        let test = tau[0].range();
        if tau
            .iter()
            .zip(diagram)
            .any(|(t, f)| t.range() != test || t.source() != f.range())
        {
            return Err(Error::NotACone);
        }
        let mut images = vec![u32::MAX; pushout.vertex];
        for (t, leg) in tau.iter().zip(&pushout.legs) {
            for (x, &q) in leg.images().iter().enumerate() {
                let slot = &mut images[q as usize];
                if *slot == u32::MAX {
                    *slot = t.images()[x];
                } else if *slot != t.images()[x] {
                    return Err(Error::NotACone);
                }
            }
        }
        if images.contains(&u32::MAX) {
            return Err(Error::NotWellDefined("pushout cone"));
        }
        Ok(raw(pushout.vertex, test, images))
    }

    pub fn is_monomorphism(f: &FinMap) -> bool {
        let mut hit = vec![false; f.range()];
        f.images()
            .iter()
            .all(|&y| !std::mem::replace(&mut hit[y as usize], true))
    }
    pub fn is_epimorphism(f: &FinMap) -> bool {
        let mut hit = vec![false; f.range()];
        for &y in f.images() {
            hit[y as usize] = true;
        }
        hit.iter().all(|&h| h)
    }
    pub fn is_isomorphism(f: &FinMap) -> bool {
        f.source() == f.range() && is_monomorphism(f)
    }
    pub fn inverse(f: &FinMap) -> Result<FinMap> {
        if !is_isomorphism(f) {
            return Err(Error::NotInvertible);
        }
        let mut images = vec![0u32; f.source()];
        for (x, &y) in f.images().iter().enumerate() {
            images[y as usize] = x as u32;
        }
        Ok(raw(f.range(), f.source(), images))
    }
    pub fn image_factorization(f: &FinMap) -> ImageFactorization<usize, FinMap> {
        let mut index = vec![u32::MAX; f.range()];
        for &y in f.images() {
            index[y as usize] = 0;
        }
        let mut embedding = Vec::new();
        for (y, slot) in index.iter_mut().enumerate() {
            if *slot == 0 {
                *slot = embedding.len() as u32;
                embedding.push(y as u32);
            }
        }
        let image = embedding.len();
        ImageFactorization {
            image,
            coastriction: raw(
                f.source(),
                image,
                f.images().iter().map(|&y| index[y as usize]).collect(),
            ),
            embedding: raw(image, f.range(), embedding),
        }
    }
    pub fn lift(alpha: &FinMap, beta: &FinMap) -> Result<Option<FinMap>> {
        if alpha.range() != beta.range() {
            return Err(Error::NotADiagram);
        }
        let mut least = vec![u32::MAX; beta.range()];
        for (x, &y) in beta.images().iter().enumerate().rev() {
            least[y as usize] = x as u32;
        }
        let images: Option<Vec<u32>> = alpha
            .images()
            .iter()
            .map(|&y| Some(least[y as usize]).filter(|&x| x != u32::MAX))
            .collect();
        Ok(images.map(|images| raw(alpha.source(), beta.source(), images)))
    }
    pub fn colift(alpha: &FinMap, beta: &FinMap) -> Result<Option<FinMap>> {
        if alpha.source() != beta.source() {
            return Err(Error::NotADiagram);
        }
        let mut images = vec![u32::MAX; beta.range()];
        for (x, &y) in beta.images().iter().enumerate() {
            let slot = &mut images[y as usize];
            if *slot == u32::MAX {
                *slot = alpha.images()[x];
            } else if *slot != alpha.images()[x] {
                return Ok(None);
            }
        }
        if images.contains(&u32::MAX) {
            if alpha.range() == 0 {
                return Ok(None);
            }
            for slot in &mut images {
                if *slot == u32::MAX {
                    *slot = 0;
                }
            }
        }
        Ok(Some(raw(beta.range(), alpha.range(), images)))
    }
    pub fn exponential(a: usize, b: usize) -> Result<usize> {
        product_size(&vec![b; a])
    }
    pub fn evaluation(a: usize, b: usize) -> Result<FinMap> {
        let e = exponential(a, b)?;
        let n = product_size(&[e, a])?;
        let weights = strides(&vec![b; a]);
        let images = (0..n)
            .map(|x| {
                let (phi, i) = (x / a, x % a);
                ((phi / weights[i]) % b) as u32
            })
            .collect();
        Ok(raw(n, b, images))
    }
    pub fn cartesian_lambda(product: &C, b: usize, f: &FinMap) -> Result<FinMap> {
        check_len("factors", 2, product.legs.len())?;
        let (x, a) = (product.legs[0].range(), product.legs[1].range());
        if f.source() != product_size(&[x, a])? || f.range() != b {
            return Err(Error::NotADiagram);
        }
        let e = exponential(a, b)?;
        let weights = strides(&vec![b; a]);
        let images = (0..x)
            .map(|xi| {
                (0..a)
                    .map(|i| f.images()[xi * a + i] as usize * weights[i])
                    .sum::<usize>() as u32
            })
            .collect();
        Ok(raw(x, e, images))
    }
    pub fn classifying_morphism(m: &FinMap) -> Result<FinMap> {
        if !is_monomorphism(m) {
            return Err(Error::NotMonomorphism);
        }
        let mut chi = vec![0u32; m.range()];
        for &y in m.images() {
            chi[y as usize] = 1;
        }
        Ok(raw(m.range(), 2, chi))
    }
    pub fn subobject(chi: &FinMap) -> Result<FinMap> {
        if chi.range() != 2 {
            return Err(Error::NotWellDefined("classifying morphism"));
        }
        let embedding: Vec<u32> = (0..chi.source() as u32)
            .filter(|&x| chi.apply(x) == 1)
            .collect();
        Ok(raw(embedding.len(), chi.source(), embedding))
    }
}

/// A random morphism `T → vertex` composed with the legs (a cone from
/// `T`), or `None` if there is none.
fn cone_from(rng: &mut Rng, cone: &Cone<usize, FinMap>, t: usize) -> Option<Vec<FinMap>> {
    let u = rng.map(t, cone.vertex)?;
    Some(
        cone.legs
            .iter()
            .map(|l| FinSets.pre_compose(&u, l).unwrap())
            .collect(),
    )
}
/// A random cocone under a colimit: a random `u: vertex → T` after each leg.
fn cocone_from(rng: &mut Rng, cocone: &Cone<usize, FinMap>, t: usize) -> Option<Vec<FinMap>> {
    let u = rng.map(cocone.vertex, t)?;
    Some(
        cocone
            .legs
            .iter()
            .map(|l| FinSets.pre_compose(l, &u).unwrap())
            .collect(),
    )
}
/// Random maps `T → ends[i]` (most of them not a cone).
fn family_into(rng: &mut Rng, t: usize, ends: &[usize]) -> Option<Vec<FinMap>> {
    ends.iter().map(|&e| rng.map(t, e)).collect()
}
/// Random maps `ends[i] → T` (most of them not a cocone).
fn family_from(rng: &mut Rng, ends: &[usize], t: usize) -> Option<Vec<FinMap>> {
    ends.iter().map(|&e| rng.map(e, t)).collect()
}

#[test]
fn products_and_coproducts_match_the_first_version() {
    let mut rng = Rng(11);
    for round in 0..300 {
        let k = rng.size(4);
        let factors: Vec<usize> = (0..k).map(|_| rng.size(6)).collect();
        let p = FinSets.direct_product(&factors).unwrap();
        assert_eq!(p, old::direct_product(&factors).unwrap());
        let s = FinSets.coproduct(&factors).unwrap();
        assert_eq!(s, old::coproduct(&factors).unwrap());
        let t = if round % 10 == 0 {
            rng.size(400)
        } else {
            rng.size(4)
        };
        for tau in [
            cone_from(&mut rng, &p, t),
            family_into(&mut rng, t, &factors),
        ]
        .into_iter()
        .flatten()
        {
            assert_eq!(
                FinSets.universal_morphism_into_direct_product(&p, &t, &tau),
                old::universal_morphism_into_direct_product(&p, t, &tau)
            );
        }
        for tau in [
            cocone_from(&mut rng, &s, t),
            family_from(&mut rng, &factors, t),
        ]
        .into_iter()
        .flatten()
        {
            assert_eq!(
                FinSets.universal_morphism_from_coproduct(&s, &t, &tau),
                old::universal_morphism_from_coproduct(&s, t, &tau)
            );
        }
        if factors.iter().product::<usize>() <= 64 {
            check::direct_product(&FinSets, &factors, &[0, 1, 2], LIMIT).unwrap();
        }
    }
    // Larger products, against the first version.
    for factors in [vec![7, 1, 13, 5], vec![1000, 3], vec![3, 1000], vec![2; 16]] {
        let p = FinSets.direct_product(&factors).unwrap();
        assert_eq!(p, old::direct_product(&factors).unwrap());
        assert_eq!(
            FinSets
                .universal_morphism_into_direct_product(&p, &p.vertex, &p.legs)
                .unwrap(),
            FinSets.identity_morphism(&p.vertex)
        );
    }
}

#[test]
fn product_sizes_and_overflow() {
    // An empty factor empties the product, whatever the others are; the
    // first version overflowed computing the others' product (2^93).
    let big = 1usize << 31;
    let p = FinSets.direct_product(&[0, big, big, big]).unwrap();
    assert_eq!(p.vertex, 0);
    assert_eq!(
        p.legs.iter().map(FinMap::range).collect::<Vec<_>>(),
        [0, big, big, big]
    );
    assert!(p.legs.iter().all(|l| l.source() == 0));
    check::direct_product(&FinSets, &[0, big, big, big], &[0], LIMIT).unwrap();
    let p = FinSets.direct_product(&[big, big, 0]).unwrap();
    assert_eq!(p.vertex, 0);
    // A factor that is not a finite set of this category, or a product
    // with 2^32 elements or more, is refused.
    assert!(matches!(
        FinSets.direct_product(&[0, 1 << 32]),
        Err(Error::TooLarge)
    ));
    assert!(matches!(
        FinSets.direct_product(&[1 << 16, 1 << 16]),
        Err(Error::TooLarge)
    ));
    // The empty product is 1.
    let one = FinSets.direct_product(&[]).unwrap();
    assert_eq!((one.vertex, one.legs.len()), (1, 0));
    assert_eq!(
        FinSets
            .universal_morphism_into_direct_product(&one, &5, &[])
            .unwrap(),
        FinMap::new(5, 1, vec![0; 5]).unwrap()
    );
    // Coproducts.
    assert!(matches!(
        FinSets.coproduct(&[1 << 31, 1 << 31]),
        Err(Error::TooLarge)
    ));
    assert_eq!(FinSets.coproduct(&[]).unwrap().vertex, 0);
}

#[test]
fn exponentials_match_the_first_version() {
    for a in 0..6usize {
        for b in 0..5usize {
            assert_eq!(FinSets.exponential(&a, &b), old::exponential(a, b));
            assert_eq!(FinSets.evaluation(&a, &b), old::evaluation(a, b));
        }
    }
    let mut rng = Rng(12);
    for _ in 0..100 {
        let (x, a, b) = (rng.size(5), rng.size(4), rng.size(4));
        let product = FinSets.direct_product(&[x, a]).unwrap();
        let Some(f) = rng.map(x * a, b) else { continue };
        let lambda = FinSets.cartesian_lambda(&product, &b, &f);
        assert_eq!(lambda, old::cartesian_lambda(&product, b, &f));
        let lambda = lambda.unwrap();
        // The direct λ-elimination inverts λ and equals the derived one.
        let direct = FinSets
            .cartesian_lambda_elimination(&a, &b, &lambda)
            .unwrap();
        assert_eq!(direct, f);
        assert_eq!(cartesian_uncurry(&FinSets, &a, &b, &lambda).unwrap(), f);
    }
    // Every g: X → B^A, for small sets, both ways.
    for (x, a, b) in [
        (2usize, 2usize, 3usize),
        (1, 3, 2),
        (3, 0, 2),
        (0, 2, 0),
        (2, 1, 1),
    ] {
        let exp = FinSets.exponential(&a, &b).unwrap();
        for g in FinSets.morphisms(&x, &exp, LIMIT).unwrap() {
            assert_eq!(
                FinSets.cartesian_lambda_elimination(&a, &b, &g),
                cartesian_uncurry(&FinSets, &a, &b, &g)
            );
        }
        let wrong = FinMap::new(x, exp + 1, vec![0; x]).unwrap();
        assert!(
            FinSets
                .cartesian_lambda_elimination(&a, &b, &wrong)
                .is_err()
        );
        assert!(cartesian_uncurry(&FinSets, &a, &b, &wrong).is_err());
    }
    // Sizes are computed, not listed (the first version allocated a
    // vector of 10^9 entries for these).
    let n = 1_000_000_000;
    assert_eq!(FinSets.exponential(&n, &0), Ok(0));
    assert_eq!(FinSets.exponential(&n, &1), Ok(1));
    assert_eq!(FinSets.exponential(&0, &n), Ok(1));
    assert_eq!(FinSets.exponential(&31, &2), Ok(1 << 31));
    assert_eq!(FinSets.exponential(&32, &2), Err(Error::TooLarge));
    assert_eq!(FinSets.exponential(&n, &2), Err(Error::TooLarge));
    assert_eq!(FinSets.exponential(&2, &(1 << 32)), Err(Error::TooLarge));
    assert_eq!(FinSets.exponential(&2, &65_535), Ok(65_535 * 65_535));
    assert_eq!(FinSets.exponential(&2, &65_536), Err(Error::TooLarge));
    assert_eq!(FinSets.evaluation(&n, &0).unwrap().source(), 0);
    // λ with a non-product cone is refused.
    let mut product = FinSets.direct_product(&[2, 2]).unwrap();
    product.vertex = 5;
    let f = FinMap::new(4, 2, vec![0; 4]).unwrap();
    assert!(FinSets.cartesian_lambda(&product, &2, &f).is_err());
}

#[test]
fn maps_are_checked() {
    // The first image out of range is reported.
    assert_eq!(
        FinMap::new(4, 3, vec![0, 5, 1, 7]),
        Err(Error::OutOfRange {
            what: "image",
            index: 1
        })
    );
    assert!(FinMap::new(3, 3, vec![2, 0, 1]).is_ok());
    assert!(FinMap::new(0, 0, vec![]).is_ok());
    assert!(matches!(
        FinMap::new(2, 3, vec![0]),
        Err(Error::WrongLength { .. })
    ));
    assert!(FinSets.is_well_defined_morphism(&FinMap::new(2, 3, vec![2, 2]).unwrap()));
}

#[test]
fn hom_sets_match_the_first_version() {
    for a in 0..5usize {
        for b in 0..5usize {
            for limit in [0usize, 1, 7, LIMIT] {
                assert_eq!(
                    FinSets.morphisms(&a, &b, limit),
                    old::morphisms(a, b, limit)
                );
            }
        }
    }
    // Counted in O(log a): one map into 1, none into 0, from a large set.
    let n = 1_000_000_000;
    assert_eq!(FinSets.morphisms(&n, &0, 0), Ok(Vec::new()));
    assert!(matches!(
        FinSets.morphisms(&n, &2, LIMIT),
        Err(Error::LimitExceeded { .. })
    ));
    let one = FinSets.morphisms(&100_000, &1, 1).unwrap();
    assert_eq!(one, [FinMap::new(100_000, 1, vec![0; 100_000]).unwrap()]);
    assert!(matches!(
        FinSets.morphisms(&(1 << 32), &1, 1),
        Err(Error::TooLarge)
    ));
}

#[test]
fn equalizers_match_the_first_version() {
    let mut rng = Rng(13);
    for round in 0..400 {
        let k = 1 + rng.size(5);
        let a = rng.size(if round % 4 == 0 { 300 } else { 8 });
        let b = 1 + rng.size(3);
        let maps: Vec<FinMap> = (0..k).map(|_| rng.map(a, b).unwrap()).collect();
        let e = FinSets.equalizer(&maps).unwrap();
        assert_eq!(e, old::equalizer(&maps).unwrap());
        // Few and many test elements: binary search and table.
        let t = if round % 2 == 0 {
            rng.size(3)
        } else {
            rng.size(2000)
        };
        for tau in [cone_from(&mut rng, &e, t), family_into(&mut rng, t, &[a])]
            .into_iter()
            .flatten()
        {
            assert_eq!(
                FinSets.universal_morphism_into_equalizer(&maps, &e, &tau[0]),
                old::universal_morphism_into_equalizer(&maps, &e, &tau[0])
            );
        }
        if a <= 4 {
            check::equalizer(&FinSets, &maps, &[0, 1, 2], LIMIT).unwrap();
        }
    }
    // Many random maps over several blocks of the filter: most blocks are
    // emptied before the last map.
    for a in [4095usize, 4096, 4097, 10_000] {
        let maps: Vec<FinMap> = (0..30).map(|_| rng.map(a, 2).unwrap()).collect();
        for k in [2, 8, 30] {
            assert_eq!(
                FinSets.equalizer(&maps[..k]).unwrap(),
                old::equalizer(&maps[..k]).unwrap()
            );
        }
    }
    // Many maps, and many equal maps.
    let first = rng.clustered(5000, 3, 3);
    let mut maps = vec![first.clone(); 20];
    let e = FinSets.equalizer(&maps).unwrap();
    assert_eq!(e.vertex, 5000);
    assert_eq!(e, old::equalizer(&maps).unwrap());
    maps.push(rng.map(5000, 3).unwrap());
    maps.push(rng.map(5000, 3).unwrap());
    assert_eq!(
        FinSets.equalizer(&maps).unwrap(),
        old::equalizer(&maps).unwrap()
    );
    // A one-map family is equalized everywhere; an empty family is refused.
    let e = FinSets.equalizer(&maps[..1]).unwrap();
    assert_eq!(e.legs[0], FinSets.identity_morphism(&5000));
    assert!(matches!(
        FinSets.equalizer(&[]),
        Err(Error::WrongLength { .. })
    ));
    // Maps into 1 agree everywhere; from the empty set there is nothing.
    let into_one = vec![FinMap::new(4, 1, vec![0; 4]).unwrap(); 3];
    let e = FinSets.equalizer(&into_one).unwrap();
    assert_eq!(e.vertex, 4);
    check::equalizer(&FinSets, &into_one, &[0, 1, 2], LIMIT).unwrap();
    let empty = [
        FinMap::new(0, 3, vec![]).unwrap(),
        FinMap::new(0, 3, vec![]).unwrap(),
    ];
    assert_eq!(FinSets.equalizer(&empty).unwrap().vertex, 0);
    check::equalizer(&FinSets, &empty, &[0, 1, 2], LIMIT).unwrap();
}

#[test]
fn coequalizers_match_the_first_version() {
    let mut rng = Rng(14);
    for round in 0..400 {
        let k = 1 + rng.size(4);
        let a = rng.size(if round % 4 == 0 { 300 } else { 6 });
        let b = 1 + rng.size(if round % 4 == 0 { 400 } else { 6 });
        let maps: Vec<FinMap> = (0..k).map(|_| rng.map(a, b).unwrap()).collect();
        let q = FinSets.coequalizer(&maps).unwrap();
        assert_eq!(q, old::coequalizer(&maps).unwrap());
        let t = rng.size(4);
        for tau in [cocone_from(&mut rng, &q, t), family_from(&mut rng, &[b], t)]
            .into_iter()
            .flatten()
        {
            assert_eq!(
                FinSets.universal_morphism_from_coequalizer(&maps, &q, &tau[0]),
                old::universal_morphism_from_coequalizer(&maps, &q, &tau[0])
            );
        }
        if b <= 3 {
            check::coequalizer(&FinSets, &maps, &[0, 1, 2, 3], LIMIT).unwrap();
        }
    }
    // Paths and binomial trees, the shapes that make union-find deep, in
    // both directions.
    let n = 4096usize;
    let up = FinMap::new(n - 1, n, (0..n as u32 - 1).collect()).unwrap();
    let next = FinMap::new(n - 1, n, (1..n as u32).collect()).unwrap();
    let mut pairs = Vec::new();
    let mut step = 1;
    while step < n {
        let mut i = 0;
        while i + step < n {
            pairs.push((i as u32, (i + step) as u32));
            i += 2 * step;
        }
        step *= 2;
    }
    let (left, right): (Vec<u32>, Vec<u32>) = pairs.iter().copied().unzip();
    let tree = [
        FinMap::new(pairs.len(), n, left.clone()).unwrap(),
        FinMap::new(pairs.len(), n, right.clone()).unwrap(),
    ];
    let reversed = [
        FinMap::new(pairs.len(), n, right).unwrap(),
        FinMap::new(pairs.len(), n, left).unwrap(),
    ];
    for maps in [
        vec![up.clone(), next.clone()],
        vec![next, up],
        tree.to_vec(),
        reversed.to_vec(),
    ] {
        let q = FinSets.coequalizer(&maps).unwrap();
        assert_eq!(q.vertex, 1);
        assert_eq!(q, old::coequalizer(&maps).unwrap());
    }
    // One map: nothing is identified. Maps into 1: one class.
    let f = rng.map(10, 7).unwrap();
    let q = FinSets.coequalizer(std::slice::from_ref(&f)).unwrap();
    assert_eq!(q.legs[0], FinSets.identity_morphism(&7));
    let into_one = vec![FinMap::new(3, 1, vec![0; 3]).unwrap(); 2];
    assert_eq!(FinSets.coequalizer(&into_one).unwrap().vertex, 1);
    check::coequalizer(&FinSets, &into_one, &[0, 1, 2], LIMIT).unwrap();
    // The empty set has the empty coequalizer.
    let empty = [
        FinMap::new(0, 0, vec![]).unwrap(),
        FinMap::new(0, 0, vec![]).unwrap(),
    ];
    assert_eq!(FinSets.coequalizer(&empty).unwrap().vertex, 0);
    check::coequalizer(&FinSets, &empty, &[0, 1, 2], LIMIT).unwrap();
}

/// A random cospan of `k` maps into `b`, its sources below `n`.
fn cospan(rng: &mut Rng, k: usize, n: usize, b: usize) -> Vec<FinMap> {
    (0..k)
        .map(|_| {
            let a = rng.size(n);
            if b < 20 {
                rng.map(a, b).unwrap()
            } else {
                // Values among a few, so that fibers are not all empty.
                rng.clustered(a, b, 4)
            }
        })
        .collect()
}

#[test]
fn fiber_products_match_the_first_version() {
    let mut rng = Rng(15);
    for round in 0..600 {
        let k = 1 + rng.size(4);
        // Small ranges (indexed by value) and large ones (sorted).
        let b = match round % 3 {
            0 => 1 + rng.size(4),
            1 => 1 + rng.size(60),
            _ => 20_000 + rng.size(40_000),
        };
        let n = if round % 5 == 0 { 40 } else { 6 };
        let diagram = cospan(&mut rng, k, n, b);
        let p = FinSets.fiber_product(&diagram).unwrap();
        assert_eq!(p, old::fiber_product(&diagram).unwrap());
        let ends: Vec<usize> = diagram.iter().map(FinMap::source).collect();
        // Few and many test elements: binary search and positions.
        for t in [rng.size(3), rng.size(3000)] {
            for tau in [cone_from(&mut rng, &p, t), family_into(&mut rng, t, &ends)]
                .into_iter()
                .flatten()
            {
                assert_eq!(
                    FinSets.universal_morphism_into_fiber_product(&diagram, &p, &tau),
                    old::universal_morphism_into_fiber_product(&diagram, &p, &tau),
                    "{diagram:?} {tau:?}"
                );
            }
        }
        if ends.iter().all(|&a| a <= 4) && p.vertex <= 16 {
            check::fiber_product(&FinSets, &diagram, &[0, 1, 2], LIMIT).unwrap();
        }
        // The derived construction agrees element for element.
        if ends.iter().product::<usize>() <= 5000 {
            let d = derived::fiber_product_from_product_and_equalizer(&FinSets, &diagram).unwrap();
            assert_eq!(d.cone, p);
        }
    }
    // Pullbacks of embeddings into a large set are intersections.
    let evens = FinMap::new(60, 1 << 30, (0..60).map(|x| 2 * x).collect()).unwrap();
    let triples = FinMap::new(40, 1 << 30, (0..40).map(|x| 3 * x).collect()).unwrap();
    let p = FinSets
        .fiber_product(&[evens.clone(), triples.clone()])
        .unwrap();
    assert_eq!(p.vertex, 20);
    let sixes: Vec<u32> = (0..20).map(|x| 6 * x).collect();
    let back = FinSets.pre_compose(&p.legs[0], &evens).unwrap();
    assert_eq!(back.images(), sixes);
    check::fiber_product(&FinSets, &[evens, triples], &[0, 1], LIMIT).unwrap();
}

#[test]
fn fiber_product_edge_cases() {
    let mut rng = Rng(16);
    // One map: its source, with the identity.
    let f = rng.map(9, 4).unwrap();
    let p = FinSets.fiber_product(std::slice::from_ref(&f)).unwrap();
    assert_eq!(p.legs, [FinSets.identity_morphism(&9)]);
    check::fiber_product(&FinSets, std::slice::from_ref(&f), &[0, 1, 2], LIMIT).unwrap();
    // Maps into 1: the product.
    let into_one: Vec<FinMap> = [2usize, 3, 2]
        .iter()
        .map(|&a| FinMap::new(a, 1, vec![0; a]).unwrap())
        .collect();
    let p = FinSets.fiber_product(&into_one).unwrap();
    assert_eq!(p, FinSets.direct_product(&[2, 3, 2]).unwrap());
    check::fiber_product(&FinSets, &into_one, &[0, 1, 2], LIMIT).unwrap();
    // An empty source, and maps between empty sets.
    let empty = [FinMap::new(0, 3, vec![]).unwrap(), rng.map(4, 3).unwrap()];
    assert_eq!(FinSets.fiber_product(&empty).unwrap().vertex, 0);
    check::fiber_product(&FinSets, &empty, &[0, 1, 2], LIMIT).unwrap();
    let nothing = [
        FinMap::new(0, 0, vec![]).unwrap(),
        FinMap::new(0, 0, vec![]).unwrap(),
    ];
    assert_eq!(FinSets.fiber_product(&nothing).unwrap().vertex, 0);
    check::fiber_product(&FinSets, &nothing, &[0, 1, 2], LIMIT).unwrap();
    // An empty diagram and a non-diagram are refused.
    assert!(matches!(
        FinSets.fiber_product(&[]),
        Err(Error::WrongLength { .. })
    ));
    assert!(matches!(
        FinSets.fiber_product(&[rng.map(2, 2).unwrap(), rng.map(2, 3).unwrap()]),
        Err(Error::NotADiagram)
    ));
    // Too large: refused before listing anything (10^10 tuples), also
    // when the count overflows u64 on the way, and when B is sorted.
    let n = 100_000;
    let constant = FinMap::new(n, 1, vec![0; n]).unwrap();
    assert_eq!(
        FinSets.fiber_product(&[constant.clone(), constant.clone()]),
        Err(Error::TooLarge)
    );
    let many = vec![constant.clone(); 6];
    assert_eq!(FinSets.fiber_product(&many), Err(Error::TooLarge));
    let sparse = FinMap::new(n, 1 << 31, vec![12_345; n]).unwrap();
    assert_eq!(
        FinSets.fiber_product(&[sparse.clone(), sparse]),
        Err(Error::TooLarge)
    );
    // 2^16 · 2^16 = 2^32 tuples: one too many.
    let wide = FinMap::new(65_536, 1, vec![0; 65_536]).unwrap();
    assert_eq!(
        FinSets.fiber_product(&[wide.clone(), wide]),
        Err(Error::TooLarge)
    );
}

#[test]
fn pushouts_match_the_first_version() {
    let mut rng = Rng(17);
    for round in 0..400 {
        let k = 1 + rng.size(4);
        let a = rng.size(if round % 4 == 0 { 200 } else { 5 });
        let span: Vec<FinMap> = (0..k)
            .map(|_| {
                let b = usize::from(a > 0) + rng.size(if round % 4 == 0 { 300 } else { 4 });
                rng.map(a, b).unwrap()
            })
            .collect();
        let q = FinSets.pushout(&span).unwrap();
        assert_eq!(q, old::pushout(&span).unwrap());
        let ends: Vec<usize> = span.iter().map(FinMap::range).collect();
        let d = derived::pushout_from_coproduct_and_coequalizer(&FinSets, &span).unwrap();
        assert_eq!(d.cone, q);
        let t = rng.size(4);
        for tau in [
            cocone_from(&mut rng, &q, t),
            family_from(&mut rng, &ends, t),
        ]
        .into_iter()
        .flatten()
        {
            let direct = FinSets.universal_morphism_from_pushout(&span, &q, &tau);
            assert_eq!(
                direct,
                old::universal_morphism_from_pushout(&span, &q, &tau)
            );
            // So does the universal morphism of the derived pushout.
            assert_eq!(
                derived::universal_morphism_from_derived_pushout(&FinSets, &d, &t, &tau).ok(),
                direct.ok()
            );
        }
        if ends.iter().all(|&b| b <= 3) {
            check::pushout(&FinSets, &span, &[0, 1, 2], LIMIT).unwrap();
        }
    }
    // A one-map span: its range. Maps from the empty set: the coproduct.
    let f = rng.map(6, 4).unwrap();
    let q = FinSets.pushout(std::slice::from_ref(&f)).unwrap();
    assert_eq!(q.legs, [FinSets.identity_morphism(&4)]);
    let from_empty = [
        FinMap::new(0, 2, vec![]).unwrap(),
        FinMap::new(0, 3, vec![]).unwrap(),
    ];
    assert_eq!(
        FinSets.pushout(&from_empty).unwrap(),
        FinSets.coproduct(&[2, 3]).unwrap()
    );
    check::pushout(&FinSets, &from_empty, &[0, 1, 2], LIMIT).unwrap();
    // Maps into 1 glue everything hit into one point.
    let into_one = vec![FinMap::new(2, 1, vec![0; 2]).unwrap(); 3];
    assert_eq!(FinSets.pushout(&into_one).unwrap().vertex, 1);
    check::pushout(&FinSets, &into_one, &[0, 1, 2], LIMIT).unwrap();
}

#[test]
fn morphism_classes_images_and_lifts_match_the_first_version() {
    let mut rng = Rng(18);
    for round in 0..600 {
        let a = rng.size(12);
        // Small ranges are indexed; large ones are sorted.
        let b = match round % 3 {
            0 => usize::from(a > 0) + rng.size(12),
            1 => a + rng.size(3),
            _ => 100_000 + rng.size(1000),
        };
        let f = if round % 6 == 1 {
            // A permutation, or an injection into a larger set.
            let mut images: Vec<u32> = (0..b as u32).collect();
            for i in (1..b).rev() {
                images.swap(i, rng.size(i + 1));
            }
            images.truncate(a);
            FinMap::new(a, b, images).unwrap()
        } else {
            rng.map(a, b).unwrap()
        };
        assert_eq!(
            FinSets.is_monomorphism(&f).unwrap(),
            old::is_monomorphism(&f)
        );
        assert_eq!(FinSets.is_epimorphism(&f).unwrap(), old::is_epimorphism(&f));
        assert_eq!(FinSets.is_isomorphism(&f).unwrap(), old::is_isomorphism(&f));
        assert_eq!(FinSets.inverse(&f), old::inverse(&f));
        assert_eq!(
            FinSets.image_factorization(&f).unwrap(),
            old::image_factorization(&f)
        );
        assert_eq!(
            FinSets.classifying_morphism(&f),
            old::classifying_morphism(&f)
        );
        if b < 1000 {
            assert_eq!(
                derived::is_monomorphism_by_kernel_pair(&FinSets, &f).unwrap(),
                old::is_monomorphism(&f)
            );
        }
        // Lifts along a map into the same set (one through f, so it exists).
        let c = rng.size(8);
        let c = if b == 0 { 0 } else { c };
        let beta = rng.map(c, b).unwrap();
        let d = if b == 0 { 0 } else { rng.size(6) };
        let alpha = rng.map(d, b).unwrap();
        assert_eq!(FinSets.lift(&alpha, &beta), old::lift(&alpha, &beta));
        if c > 0 {
            let d = rng.size(6);
            let h = rng.map(d, c).unwrap();
            let through = FinSets.pre_compose(&h, &beta).unwrap();
            assert_eq!(FinSets.lift(&through, &beta), old::lift(&through, &beta));
            assert!(FinSets.lift(&through, &beta).unwrap().is_some());
        }
        // Colifts.
        let range = rng.size(4).max(usize::from(a > 0));
        let alpha = rng.map(a, range).unwrap();
        assert_eq!(FinSets.colift(&alpha, &f), old::colift(&alpha, &f));
        // Subobjects.
        let chi = rng.map(a, 2).unwrap();
        assert_eq!(FinSets.subobject(&chi), old::subobject(&chi));
    }
    // Pigeonhole answers, a large non-injective map, and the empty map.
    let narrow = rng.map(10_000, 9_999).unwrap();
    assert!(!FinSets.is_monomorphism(&narrow).unwrap());
    let wide = rng.map(9_999, 10_000).unwrap();
    assert!(!FinSets.is_epimorphism(&wide).unwrap());
    assert!(matches!(FinSets.inverse(&wide), Err(Error::NotInvertible)));
    let empty = FinMap::new(0, 0, vec![]).unwrap();
    assert!(FinSets.is_isomorphism(&empty).unwrap());
    assert_eq!(FinSets.inverse(&empty).unwrap(), empty);
    let duplicate = FinMap::new(2, 1 << 31, vec![7, 7]).unwrap();
    assert!(!FinSets.is_monomorphism(&duplicate).unwrap());
    let image = FinSets.image_factorization(&duplicate).unwrap();
    assert_eq!(image.embedding.images(), [7]);
    assert_eq!(image.coastriction.images(), [0, 0]);
    let beta = FinMap::new(3, 1 << 31, vec![9, 5, 9]).unwrap();
    let alpha = FinMap::new(3, 1 << 31, vec![9, 9, 5]).unwrap();
    assert_eq!(
        FinSets.lift(&alpha, &beta).unwrap().unwrap().images(),
        [0, 0, 1]
    );
    let missing = FinMap::new(1, 1 << 31, vec![6]).unwrap();
    assert_eq!(FinSets.lift(&missing, &beta).unwrap(), None);
}

/// Cones that are not the computed ones are refused (the first version
/// indexed out of bounds on some of these), and test morphisms that do not
/// form a cone are refused with `NotACone` on every path.
#[test]
fn universal_morphisms_check_the_given_cone() {
    let mut rng = Rng(19);
    let f = rng.map(6, 3).unwrap();
    let g = rng.map(6, 3).unwrap();
    // Coequalizer: a vertex smaller than the projection's range.
    let mut q = FinSets.coequalizer(&[f.clone(), g.clone()]).unwrap();
    let tau = FinSets.pre_compose(&q.legs[0], &FinSets.identity_morphism(&q.vertex));
    q.vertex -= 1;
    assert!(matches!(
        FinSets.universal_morphism_from_coequalizer(&[f.clone(), g.clone()], &q, &tau.unwrap()),
        Err(Error::NotWellDefined(_))
    ));
    // Pushout: legs from the wrong sets.
    let span = [rng.map(4, 3).unwrap(), rng.map(4, 2).unwrap()];
    let mut po = FinSets.pushout(&span).unwrap();
    let tau = cocone_from(&mut rng, &po, 2).unwrap();
    po.legs.swap(0, 1);
    assert!(matches!(
        FinSets.universal_morphism_from_pushout(&span, &po, &tau),
        Err(Error::NotWellDefined(_)) | Err(Error::NotACone)
    ));
    po.legs.swap(0, 1);
    po.vertex += 1;
    assert!(matches!(
        FinSets.universal_morphism_from_pushout(&span, &po, &tau),
        Err(Error::NotWellDefined(_))
    ));
    // Fiber product: legs of the wrong length, or a wrong vertex.
    let cospan = [
        FinMap::new(5, 2, vec![0, 1, 0, 1, 1]).unwrap(),
        FinMap::new(4, 2, vec![1, 0, 0, 1]).unwrap(),
    ];
    let p = FinSets.fiber_product(&cospan).unwrap();
    let tau = cone_from(&mut rng, &p, 3000).unwrap();
    let mut short = p.clone();
    short.vertex += 1;
    for t in [&tau[..], &cone_from(&mut rng, &p, 1).unwrap()[..]] {
        assert!(matches!(
            FinSets.universal_morphism_into_fiber_product(&cospan, &short, t),
            Err(Error::NotWellDefined(_))
        ));
    }
    let mut wrong = p.clone();
    wrong.legs.swap(0, 1);
    assert!(matches!(
        FinSets.universal_morphism_into_fiber_product(&cospan, &wrong, &tau),
        Err(Error::NotWellDefined(_))
    ));
    // Equalizer: an embedding from the wrong set.
    let pair = [rng.map(50, 2).unwrap(), rng.map(50, 2).unwrap()];
    let mut e = FinSets.equalizer(&pair).unwrap();
    let tau = FinSets.identity_morphism(&50);
    e.vertex += 1;
    assert!(matches!(
        FinSets.universal_morphism_into_equalizer(&pair, &e, &tau),
        Err(Error::NotWellDefined(_))
    ));
    // Non-cones, with few and with many test elements.
    let e = FinSets.equalizer(&pair).unwrap();
    for t in [1usize, 5000] {
        let outside = (0..50u32)
            .find(|&x| pair[0].apply(x) != pair[1].apply(x))
            .unwrap();
        let tau = FinMap::new(t, 50, vec![outside; t]).unwrap();
        assert_eq!(
            FinSets.universal_morphism_into_equalizer(&pair, &e, &tau),
            Err(Error::NotACone)
        );
        let x = (0..5u32)
            .find(|&x| cospan[0].apply(x) != cospan[1].apply(0))
            .unwrap();
        let tau = [
            FinMap::new(t, 5, vec![x; t]).unwrap(),
            FinMap::new(t, 4, vec![0; t]).unwrap(),
        ];
        assert_eq!(
            FinSets.universal_morphism_into_fiber_product(&cospan, &p, &tau),
            Err(Error::NotACone)
        );
    }
}

/// Larger random inputs against the first version (a few seconds in a
/// debug build).
#[test]
fn larger_inputs_match_the_first_version() {
    let mut rng = Rng(20);
    for _ in 0..3 {
        let n = 20_000;
        let pair = [rng.map(n, n).unwrap(), rng.map(n, n).unwrap()];
        let p = FinSets.fiber_product(&pair).unwrap();
        assert_eq!(p, old::fiber_product(&pair).unwrap());
        assert_eq!(
            FinSets.universal_morphism_into_fiber_product(&pair, &p, &p.legs),
            Ok(FinSets.identity_morphism(&p.vertex))
        );
        let triple = cospan(&mut rng, 3, 300, 7);
        let p = FinSets.fiber_product(&triple).unwrap();
        assert_eq!(p, old::fiber_product(&triple).unwrap());
        assert_eq!(
            FinSets.universal_morphism_into_fiber_product(&triple, &p, &p.legs),
            Ok(FinSets.identity_morphism(&p.vertex))
        );
        let tau = cone_from(&mut rng, &p, 50).unwrap();
        assert_eq!(
            FinSets.universal_morphism_into_fiber_product(&triple, &p, &tau),
            old::universal_morphism_into_fiber_product(&triple, &p, &tau)
        );
        let q = FinSets.pushout(&pair).unwrap();
        assert_eq!(q, old::pushout(&pair).unwrap());
        let c = FinSets.coequalizer(&pair).unwrap();
        assert_eq!(c, old::coequalizer(&pair).unwrap());
        let tau = cocone_from(&mut rng, &c, 5).unwrap();
        assert_eq!(
            FinSets.universal_morphism_from_coequalizer(&pair, &c, &tau[0]),
            old::universal_morphism_from_coequalizer(&pair, &c, &tau[0])
        );
        let small = [rng.map(n, 3).unwrap(), rng.map(n, 3).unwrap()];
        let e = FinSets.equalizer(&small).unwrap();
        assert_eq!(e, old::equalizer(&small).unwrap());
        assert_eq!(
            FinSets.universal_morphism_into_equalizer(&small, &e, &e.legs[0]),
            Ok(FinSets.identity_morphism(&e.vertex))
        );
        let f = rng.map(n, 3 * n).unwrap();
        assert_eq!(
            FinSets.image_factorization(&f).unwrap(),
            old::image_factorization(&f)
        );
        let chi = rng.map(n, 2).unwrap();
        assert_eq!(FinSets.subobject(&chi), old::subobject(&chi));
        let none = FinMap::new(n, 2, vec![0; n]).unwrap();
        assert_eq!(FinSets.subobject(&none).unwrap().source(), 0);
    }
}

/// Regression: before the review of round 5, `cartesian_lambda` read the
/// elements of `X × A` by the computed numbering whatever product cone it
/// was given, so along a product cone with its vertex permuted it returned
/// a map that is not the transpose. Along `(V, s ; p, s ; q)` for a
/// bijection `s`, the transpose of `f` is that of `s⁻¹ ; f` along the
/// computed cone, and `(λf × id_A) ; ev = f` holds along the given cone.
#[test]
fn transpose_along_any_product_cone() {
    let mut rng = Rng(0x5eed_0005);
    for _ in 0..200 {
        let (x, a, b) = (rng.size(5), rng.size(4), rng.size(4));
        let n = x * a;
        let product = FinSets.direct_product(&[x, a]).unwrap();
        let Some(f) = rng.map(n, b) else { continue };
        // A random bijection `s` of the vertex, by swaps.
        let mut s: Vec<u32> = (0..n as u32).collect();
        for i in (1..n).rev() {
            s.swap(i, rng.size(i + 1));
        }
        let s = FinMap::new(n, n, s).unwrap();
        let mut inverse = vec![0u32; n];
        for (v, &w) in s.images().iter().enumerate() {
            inverse[w as usize] = v as u32;
        }
        let inverse = FinMap::new(n, n, inverse).unwrap();
        let other = Cone {
            vertex: n,
            legs: product
                .legs
                .iter()
                .map(|leg| FinSets.pre_compose(&s, leg).unwrap())
                .collect(),
        };
        let lambda = FinSets.cartesian_lambda(&other, &b, &f).unwrap();
        let expected = FinSets
            .cartesian_lambda(&product, &b, &FinSets.pre_compose(&inverse, &f).unwrap())
            .unwrap();
        assert_eq!(lambda, expected);
        // `(λf × id_A) ; ev = f` along the given cone: `f(v) = λf(p'(v))
        // evaluated at q'(v)`.
        let flat = FinSets
            .cartesian_lambda_elimination(&a, &b, &lambda)
            .unwrap();
        for v in 0..n {
            let (xi, i) = (other.legs[0].images()[v], other.legs[1].images()[v]);
            assert_eq!(flat.images()[xi as usize * a + i as usize], f.images()[v]);
        }
    }
    // Legs that do not pair the vertex bijectively with `X × A`.
    let product = FinSets.direct_product(&[2, 2]).unwrap();
    let collapse = FinMap::new(4, 4, vec![0, 0, 2, 3]).unwrap();
    let not_a_product = Cone {
        vertex: 4,
        legs: product
            .legs
            .iter()
            .map(|leg| FinSets.pre_compose(&collapse, leg).unwrap())
            .collect(),
    };
    let f = FinMap::new(4, 2, vec![0, 1, 1, 0]).unwrap();
    assert_eq!(
        FinSets.cartesian_lambda(&not_a_product, &2, &f),
        Err(Error::NotWellDefined("product cone"))
    );
    // A leg whose source is not the vertex.
    let mut wrong = FinSets.direct_product(&[2, 2]).unwrap();
    wrong.legs[0] = FinMap::new(3, 2, vec![0, 0, 1]).unwrap();
    assert_eq!(
        FinSets.cartesian_lambda(&wrong, &2, &f),
        Err(Error::NotWellDefined("product cone"))
    );
}
