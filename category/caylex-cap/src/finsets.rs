//! The category of finite sets, skeletal: the object `n` is the set
//! `0..n`, a morphism `n → m` is a map given by its images. It has every
//! finite limit and colimit, images, lifts and colifts, exponentials and a
//! subobject classifier (it is a topos).
//!
//! **Numbering.** Constructions number their elements canonically, so the
//! results are equal (not just isomorphic) whichever way they are derived:
//! a product numbers tuples lexicographically (the first factor most
//! significant), so `(x_1, …, x_k) ↦ Σ x_i · Π_{j>i} n_j`; an equalizer, a
//! fiber product and a subobject keep their elements in increasing order of
//! the ambient code; a coequalizer and a pushout number classes by their
//! least element; a coproduct places its summands one after another.
//! In particular the fiber product computed directly equals the equalizer
//! of `π_i ; f_i` in the product, and the pushout equals the coequalizer of
//! `f_i ; ι_i` in the coproduct (the tests check both).
use crate::category::{Category, FiniteHomSets};
use crate::error::{Error, Result};
use crate::limits::{
    Cone, ConeOf, HasCoequalizers, HasCoproducts, HasDirectProducts, HasEqualizers,
    HasFiberProducts, HasInitialObject, HasPushouts, HasTerminalObject, IsomorphismTests,
};
use crate::structure::{
    CartesianClosed, HasImages, HasLifts, HasSubobjectClassifier, ImageFactorization,
};

/// Sets have at most this many elements, so that elements and the
/// end of a range of elements fit in `u32`.
const MAX_SIZE: usize = u32::MAX as usize;

/// The category of finite sets.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct FinSets;

/// A map `0..source → 0..range`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct FinMap {
    source: usize,
    range: usize,
    images: Vec<u32>,
}

impl FinMap {
    /// Checks that there are `source` images, each below `range`.
    pub fn new(source: usize, range: usize, images: Vec<u32>) -> Result<Self> {
        size(source)?;
        size(range)?;
        if images.len() != source {
            return Err(Error::WrongLength {
                what: "images",
                expected: source,
                actual: images.len(),
            });
        }
        if let Some(index) = images.iter().position(|&y| y as usize >= range) {
            return Err(Error::OutOfRange {
                what: "image",
                index,
            });
        }
        Ok(Self {
            source,
            range,
            images,
        })
    }
    pub fn source(&self) -> usize {
        self.source
    }
    pub fn range(&self) -> usize {
        self.range
    }
    pub fn images(&self) -> &[u32] {
        &self.images
    }
    /// The image of `x` (`x < source`).
    pub fn apply(&self, x: u32) -> u32 {
        self.images[x as usize]
    }
    /// A map known to be well defined.
    pub(crate) fn raw(source: usize, range: usize, images: Vec<u32>) -> Self {
        debug_assert!(images.len() == source && images.iter().all(|&y| (y as usize) < range));
        Self {
            source,
            range,
            images,
        }
    }
}

fn size(n: usize) -> Result<usize> {
    if n > MAX_SIZE {
        Err(Error::TooLarge)
    } else {
        Ok(n)
    }
}
/// `Π sizes`, or [`Error::TooLarge`].
fn product_size(sizes: &[usize]) -> Result<usize> {
    sizes
        .iter()
        .try_fold(1usize, |acc, &n| acc.checked_mul(n))
        .filter(|&n| n <= MAX_SIZE)
        .ok_or(Error::TooLarge)
}
/// The positional weights of the lexicographic numbering of tuples.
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

/// Union-find with path halving and union by size.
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
    /// The class of each element, numbered by least element, and the least
    /// element of each class.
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

impl Category for FinSets {
    type Object = usize;
    type Morphism = FinMap;
    fn source(&self, f: &FinMap) -> usize {
        f.source
    }
    fn range(&self, f: &FinMap) -> usize {
        f.range
    }
    fn identity_morphism(&self, &a: &usize) -> FinMap {
        FinMap::raw(a, a, (0..a as u32).collect())
    }
    fn pre_compose(&self, f: &FinMap, g: &FinMap) -> Result<FinMap> {
        if f.range != g.source {
            return Err(Error::NotComposable);
        }
        Ok(FinMap::raw(
            f.source,
            g.range,
            f.images.iter().map(|&x| g.images[x as usize]).collect(),
        ))
    }
    fn is_equal_for_morphisms(&self, f: &FinMap, g: &FinMap) -> bool {
        f == g
    }
    fn is_well_defined_object(&self, &a: &usize) -> bool {
        a <= MAX_SIZE
    }
    fn is_well_defined_morphism(&self, f: &FinMap) -> bool {
        f.source <= MAX_SIZE
            && f.range <= MAX_SIZE
            && f.images.len() == f.source
            && f.images.iter().all(|&y| (y as usize) < f.range)
    }
}

impl FiniteHomSets for FinSets {
    /// The `b^a` maps `a → b`, in lexicographic order of their images.
    fn morphisms(&self, &a: &usize, &b: &usize, limit: usize) -> Result<Vec<FinMap>> {
        let count = (0..a).try_fold(1usize, |acc, _| acc.checked_mul(b));
        match count {
            Some(0) => return Ok(Vec::new()),
            Some(count) if count <= limit => {}
            _ => return Err(Error::LimitExceeded { limit }),
        }
        let mut out = Vec::new();
        let mut images = vec![0u32; a];
        loop {
            out.push(FinMap::raw(a, b, images.clone()));
            // The next tuple, the last coordinate fastest.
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
}

impl HasTerminalObject for FinSets {
    fn terminal_object(&self) -> Result<usize> {
        Ok(1)
    }
    fn universal_morphism_into_terminal_object(
        &self,
        &terminal: &usize,
        &a: &usize,
    ) -> Result<FinMap> {
        if terminal != 1 {
            return Err(Error::NotWellDefined("terminal object"));
        }
        Ok(FinMap::raw(size(a)?, 1, vec![0; a]))
    }
}
impl HasInitialObject for FinSets {
    fn initial_object(&self) -> Result<usize> {
        Ok(0)
    }
    fn universal_morphism_from_initial_object(
        &self,
        &initial: &usize,
        &a: &usize,
    ) -> Result<FinMap> {
        if initial != 0 {
            return Err(Error::NotWellDefined("initial object"));
        }
        Ok(FinMap::raw(0, size(a)?, Vec::new()))
    }
}

impl HasDirectProducts for FinSets {
    fn direct_product(&self, factors: &[usize]) -> Result<ConeOf<Self>> {
        let n = product_size(factors)?;
        let strides = strides(factors);
        let legs = factors
            .iter()
            .zip(&strides)
            .map(|(&m, &s)| FinMap::raw(n, m, (0..n).map(|x| ((x / s) % m) as u32).collect()))
            .collect();
        Ok(Cone { vertex: n, legs })
    }
    fn universal_morphism_into_direct_product(
        &self,
        product: &ConeOf<Self>,
        &test: &usize,
        tau: &[FinMap],
    ) -> Result<FinMap> {
        check_len("test morphisms", product.legs.len(), tau.len())?;
        let factors: Vec<usize> = product.legs.iter().map(|p| p.range).collect();
        if product_size(&factors)? != product.vertex {
            return Err(Error::NotWellDefined("product cone"));
        }
        if tau
            .iter()
            .zip(&factors)
            .any(|(t, &m)| t.source != test || t.range != m)
        {
            return Err(Error::NotACone);
        }
        let strides = strides(&factors);
        let images = (0..test)
            .map(|x| {
                tau.iter()
                    .zip(&strides)
                    .map(|(t, &s)| t.images[x] as usize * s)
                    .sum::<usize>() as u32
            })
            .collect();
        Ok(FinMap::raw(test, product.vertex, images))
    }
}

impl HasCoproducts for FinSets {
    fn coproduct(&self, cofactors: &[usize]) -> Result<ConeOf<Self>> {
        let n = cofactors
            .iter()
            .try_fold(0usize, |acc, &m| acc.checked_add(m))
            .filter(|&n| n <= MAX_SIZE)
            .ok_or(Error::TooLarge)?;
        let mut offset = 0u32;
        let legs = cofactors
            .iter()
            .map(|&m| {
                let leg = FinMap::raw(m, n, (offset..offset + m as u32).collect());
                offset += m as u32;
                leg
            })
            .collect();
        Ok(Cone { vertex: n, legs })
    }
    fn universal_morphism_from_coproduct(
        &self,
        coproduct: &ConeOf<Self>,
        &test: &usize,
        tau: &[FinMap],
    ) -> Result<FinMap> {
        check_len("test morphisms", coproduct.legs.len(), tau.len())?;
        if tau
            .iter()
            .zip(&coproduct.legs)
            .any(|(t, i)| t.source != i.source || t.range != test)
        {
            return Err(Error::NotACone);
        }
        let images: Vec<u32> = tau.iter().flat_map(|t| t.images.iter().copied()).collect();
        check_len("coproduct", coproduct.vertex, images.len())?;
        Ok(FinMap::raw(coproduct.vertex, test, images))
    }
}

/// The common source and range of a non-empty parallel family.
fn parallel(morphisms: &[FinMap]) -> Result<(usize, usize)> {
    let first = morphisms.first().ok_or(Error::WrongLength {
        what: "morphisms",
        expected: 1,
        actual: 0,
    })?;
    if morphisms
        .iter()
        .any(|f| f.source != first.source || f.range != first.range)
    {
        return Err(Error::NotParallel);
    }
    Ok((first.source, first.range))
}

impl HasEqualizers for FinSets {
    fn equalizer(&self, morphisms: &[FinMap]) -> Result<ConeOf<Self>> {
        let (a, _) = parallel(morphisms)?;
        let (first, rest) = morphisms.split_first().expect("non-empty");
        let embedding: Vec<u32> = (0..a as u32)
            .filter(|&x| rest.iter().all(|f| f.apply(x) == first.apply(x)))
            .collect();
        let e = embedding.len();
        Ok(Cone {
            vertex: e,
            legs: vec![FinMap::raw(e, a, embedding)],
        })
    }
    fn universal_morphism_into_equalizer(
        &self,
        morphisms: &[FinMap],
        equalizer: &ConeOf<Self>,
        tau: &FinMap,
    ) -> Result<FinMap> {
        let (a, _) = parallel(morphisms)?;
        let embedding = equalizer
            .legs
            .first()
            .ok_or(Error::NotWellDefined("equalizer cone"))?;
        if tau.range != a || embedding.range != a {
            return Err(Error::NotACone);
        }
        // The embedding is increasing, so the preimage is a binary search;
        // an element outside the equalizer means `tau` does not equalize.
        let images = tau
            .images
            .iter()
            .map(|&x| {
                embedding
                    .images
                    .binary_search(&x)
                    .map(|i| i as u32)
                    .map_err(|_| Error::NotACone)
            })
            .collect::<Result<Vec<_>>>()?;
        Ok(FinMap::raw(tau.source, equalizer.vertex, images))
    }
}

impl HasCoequalizers for FinSets {
    fn coequalizer(&self, morphisms: &[FinMap]) -> Result<ConeOf<Self>> {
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
            legs: vec![FinMap::raw(b, q, class)],
        })
    }
    fn universal_morphism_from_coequalizer(
        &self,
        morphisms: &[FinMap],
        coequalizer: &ConeOf<Self>,
        tau: &FinMap,
    ) -> Result<FinMap> {
        let (_, b) = parallel(morphisms)?;
        let projection = coequalizer
            .legs
            .first()
            .ok_or(Error::NotWellDefined("coequalizer cone"))?;
        if tau.source != b || projection.source != b {
            return Err(Error::NotACone);
        }
        // `tau` must be constant on each class; its value there is the
        // universal morphism.
        let mut images = vec![u32::MAX; coequalizer.vertex];
        for (x, &q) in projection.images.iter().enumerate() {
            let slot = &mut images[q as usize];
            if *slot == u32::MAX {
                *slot = tau.images[x];
            } else if *slot != tau.images[x] {
                return Err(Error::NotACone);
            }
        }
        if images.contains(&u32::MAX) {
            return Err(Error::NotWellDefined("coequalizer cone"));
        }
        Ok(FinMap::raw(coequalizer.vertex, tau.range, images))
    }
}

/// The common range of a non-empty cospan, or common source of a span.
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

impl HasFiberProducts for FinSets {
    /// The tuples `(x_1, …, x_k)` with `f_1(x_1) = … = f_k(x_k)`, in
    /// lexicographic order: for each `x_1`, the preimages of `f_1(x_1)`
    /// under the other maps (bucketed by value) are combined. Cost
    /// `O(Σ |A_i| + |B| + k · |P|)`.
    fn fiber_product(&self, diagram: &[FinMap]) -> Result<ConeOf<Self>> {
        let b = common(diagram, |f| f.range)?;
        let k = diagram.len();
        // Preimages of each value under f_2, …, f_k, increasing.
        let buckets: Vec<Vec<Vec<u32>>> = diagram[1..]
            .iter()
            .map(|f| {
                let mut bucket = vec![Vec::new(); b];
                for (x, &y) in f.images.iter().enumerate() {
                    bucket[y as usize].push(x as u32);
                }
                bucket
            })
            .collect();
        let mut legs: Vec<Vec<u32>> = vec![Vec::new(); k];
        let mut position = vec![0usize; k.saturating_sub(1)];
        for x in 0..diagram[0].source as u32 {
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
                // The next combination, the last list fastest; done when
                // every position wraps around.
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
            .map(|(images, f)| FinMap::raw(p, f.source, images))
            .collect();
        Ok(Cone { vertex: p, legs })
    }
    fn universal_morphism_into_fiber_product(
        &self,
        diagram: &[FinMap],
        fiber_product: &ConeOf<Self>,
        tau: &[FinMap],
    ) -> Result<FinMap> {
        common(diagram, |f| f.range)?;
        check_len("test morphisms", diagram.len(), tau.len())?;
        check_len(
            "fiber product legs",
            diagram.len(),
            fiber_product.legs.len(),
        )?;
        let test = tau[0].source;
        if tau
            .iter()
            .zip(diagram)
            .any(|(t, f)| t.source != test || t.range != f.source)
        {
            return Err(Error::NotACone);
        }
        // The elements are in lexicographic order of their tuples, so each
        // tuple `(tau_1(x), …, tau_k(x))` is found by binary search; a tuple
        // that is missing means the test morphisms do not commute.
        let p = fiber_product.vertex;
        let legs = &fiber_product.legs;
        let images = (0..test)
            .map(|x| {
                let target: Vec<u32> = tau.iter().map(|t| t.images[x]).collect();
                let (mut lo, mut hi) = (0usize, p);
                while lo < hi {
                    let mid = lo + (hi - lo) / 2;
                    let here = legs.iter().map(|l| l.images[mid]);
                    match here.cmp(target.iter().copied()) {
                        std::cmp::Ordering::Less => lo = mid + 1,
                        std::cmp::Ordering::Greater => hi = mid,
                        std::cmp::Ordering::Equal => return Ok(mid as u32),
                    }
                }
                Err(Error::NotACone)
            })
            .collect::<Result<Vec<_>>>()?;
        Ok(FinMap::raw(test, p, images))
    }
}

impl HasPushouts for FinSets {
    /// The disjoint union of the `B_i` modulo `f_i(a) ~ f_j(a)`, classes
    /// numbered by their least element in the union.
    fn pushout(&self, diagram: &[FinMap]) -> Result<ConeOf<Self>> {
        let a = common(diagram, |f| f.source)?;
        let sizes: Vec<usize> = diagram.iter().map(|f| f.range).collect();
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
            .map(|(&m, &o)| FinMap::raw(m, q, class[o as usize..o as usize + m].to_vec()))
            .collect();
        Ok(Cone { vertex: q, legs })
    }
    fn universal_morphism_from_pushout(
        &self,
        diagram: &[FinMap],
        pushout: &ConeOf<Self>,
        tau: &[FinMap],
    ) -> Result<FinMap> {
        common(diagram, |f| f.source)?;
        check_len("test morphisms", diagram.len(), tau.len())?;
        check_len("pushout legs", diagram.len(), pushout.legs.len())?;
        let test = tau[0].range;
        if tau
            .iter()
            .zip(diagram)
            .any(|(t, f)| t.range != test || t.source != f.range)
        {
            return Err(Error::NotACone);
        }
        // Each `tau_i` must be constant on the classes; that value is the
        // universal morphism.
        let mut images = vec![u32::MAX; pushout.vertex];
        for (t, leg) in tau.iter().zip(&pushout.legs) {
            for (x, &q) in leg.images.iter().enumerate() {
                let slot = &mut images[q as usize];
                if *slot == u32::MAX {
                    *slot = t.images[x];
                } else if *slot != t.images[x] {
                    return Err(Error::NotACone);
                }
            }
        }
        if images.contains(&u32::MAX) {
            return Err(Error::NotWellDefined("pushout cone"));
        }
        Ok(FinMap::raw(pushout.vertex, test, images))
    }
}

impl IsomorphismTests for FinSets {
    fn is_monomorphism(&self, f: &FinMap) -> Result<bool> {
        let mut hit = vec![false; f.range];
        Ok(f.images
            .iter()
            .all(|&y| !std::mem::replace(&mut hit[y as usize], true)))
    }
    fn is_epimorphism(&self, f: &FinMap) -> Result<bool> {
        let mut hit = vec![false; f.range];
        for &y in &f.images {
            hit[y as usize] = true;
        }
        Ok(hit.iter().all(|&h| h))
    }
    fn is_isomorphism(&self, f: &FinMap) -> Result<bool> {
        Ok(f.source == f.range && self.is_monomorphism(f)?)
    }
    fn inverse(&self, f: &FinMap) -> Result<FinMap> {
        if !self.is_isomorphism(f)? {
            return Err(Error::NotInvertible);
        }
        let mut images = vec![0u32; f.source];
        for (x, &y) in f.images.iter().enumerate() {
            images[y as usize] = x as u32;
        }
        Ok(FinMap::raw(f.range, f.source, images))
    }
}

impl HasImages for FinSets {
    /// The image as the set of values in increasing order.
    fn image_factorization(&self, f: &FinMap) -> Result<ImageFactorization<usize, FinMap>> {
        let mut index = vec![u32::MAX; f.range];
        for &y in &f.images {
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
        Ok(ImageFactorization {
            image,
            coastriction: FinMap::raw(
                f.source,
                image,
                f.images.iter().map(|&y| index[y as usize]).collect(),
            ),
            embedding: FinMap::raw(image, f.range, embedding),
        })
    }
}

impl HasLifts for FinSets {
    /// Exists iff the image of `alpha` lies in that of `beta`; each `x` goes
    /// to the least preimage of `alpha(x)`.
    fn lift(&self, alpha: &FinMap, beta: &FinMap) -> Result<Option<FinMap>> {
        if alpha.range != beta.range {
            return Err(Error::NotADiagram);
        }
        let mut least = vec![u32::MAX; beta.range];
        for (x, &y) in beta.images.iter().enumerate().rev() {
            least[y as usize] = x as u32;
        }
        let images: Option<Vec<u32>> = alpha
            .images
            .iter()
            .map(|&y| Some(least[y as usize]).filter(|&x| x != u32::MAX))
            .collect();
        Ok(images.map(|images| FinMap::raw(alpha.source, beta.source, images)))
    }
    /// Exists iff `beta(x) = beta(x')` implies `alpha(x) = alpha(x')`, and
    /// `C` is non-empty when `beta` misses an element; elements outside the
    /// image of `beta` go to `0`.
    fn colift(&self, alpha: &FinMap, beta: &FinMap) -> Result<Option<FinMap>> {
        if alpha.source != beta.source {
            return Err(Error::NotADiagram);
        }
        let mut images = vec![u32::MAX; beta.range];
        for (x, &y) in beta.images.iter().enumerate() {
            let slot = &mut images[y as usize];
            if *slot == u32::MAX {
                *slot = alpha.images[x];
            } else if *slot != alpha.images[x] {
                return Ok(None);
            }
        }
        if images.contains(&u32::MAX) {
            if alpha.range == 0 {
                return Ok(None);
            }
            for slot in &mut images {
                if *slot == u32::MAX {
                    *slot = 0;
                }
            }
        }
        Ok(Some(FinMap::raw(beta.range, alpha.range, images)))
    }
}

impl CartesianClosed for FinSets {
    /// `B^A`, the maps `A → B` numbered as `A`-tuples of `B` (the product
    /// of `A` copies of `B`): `φ ↦ Σ_i φ(i) · |B|^{|A|-1-i}`.
    fn exponential(&self, &a: &usize, &b: &usize) -> Result<usize> {
        product_size(&vec![b; a])
    }
    /// `ev(φ, i) = φ(i)`, where `(φ, i)` is element `φ · |A| + i` of the
    /// product `B^A × A`.
    fn evaluation(&self, &a: &usize, &b: &usize) -> Result<FinMap> {
        let e = self.exponential(&a, &b)?;
        let n = product_size(&[e, a])?;
        let weights = strides(&vec![b; a]);
        let images = (0..n)
            .map(|x| {
                let (phi, i) = (x / a, x % a);
                ((phi / weights[i]) % b) as u32
            })
            .collect();
        Ok(FinMap::raw(n, b, images))
    }
    /// `λf(ξ) = Σ_i f(ξ, i) · |B|^{|A|-1-i}`.
    fn cartesian_lambda(&self, product: &ConeOf<Self>, &b: &usize, f: &FinMap) -> Result<FinMap> {
        check_len("factors", 2, product.legs.len())?;
        let (x, a) = (product.legs[0].range, product.legs[1].range);
        if f.source != product_size(&[x, a])? || f.range != b {
            return Err(Error::NotADiagram);
        }
        let e = self.exponential(&a, &b)?;
        let weights = strides(&vec![b; a]);
        let images = (0..x)
            .map(|xi| {
                (0..a)
                    .map(|i| f.images[xi * a + i] as usize * weights[i])
                    .sum::<usize>() as u32
            })
            .collect();
        Ok(FinMap::raw(x, e, images))
    }
}

impl HasSubobjectClassifier for FinSets {
    /// `Ω = 2 = {false, true}`.
    fn subobject_classifier(&self) -> Result<usize> {
        Ok(2)
    }
    fn truth_morphism(&self) -> Result<FinMap> {
        Ok(FinMap::raw(1, 2, vec![1]))
    }
    fn classifying_morphism(&self, m: &FinMap) -> Result<FinMap> {
        if !self.is_monomorphism(m)? {
            return Err(Error::NotMonomorphism);
        }
        let mut chi = vec![0u32; m.range];
        for &y in &m.images {
            chi[y as usize] = 1;
        }
        Ok(FinMap::raw(m.range, 2, chi))
    }
    /// The elements where `chi` is true, in increasing order (the pullback
    /// of `true` along `chi`).
    fn subobject(&self, chi: &FinMap) -> Result<FinMap> {
        if chi.range != 2 {
            return Err(Error::NotWellDefined("classifying morphism"));
        }
        let embedding: Vec<u32> = (0..chi.source as u32)
            .filter(|&x| chi.apply(x) == 1)
            .collect();
        Ok(FinMap::raw(embedding.len(), chi.source, embedding))
    }
}
