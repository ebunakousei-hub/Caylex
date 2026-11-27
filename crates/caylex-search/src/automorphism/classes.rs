//! Conjugacy classes of permutation groups by random search, complete by
//! the class equation.
use super::AutomorphismOptions;
use crate::{ExtraVertexRefiner, GroupRefiner, SearchProblem, canonical_in_group, centralizer};
use caylex_backtrack::SearchConfig;
use caylex_bsgs::PermutationGroup;
use caylex_core::{Error, GroupOrder, Result};
use caylex_graph::ColoredDigraph;
use caylex_permutation::Permutation;
use std::collections::HashMap;

/// A conjugacy class of a permutation group.
#[derive(Clone, Debug)]
pub struct ConjugacyClass {
    pub representative: Permutation,
    pub centralizer: PermutationGroup,
    pub size: GroupOrder,
    pub element_order: GroupOrder,
}

/// `x^c = c⁻¹ x c` (apply `c⁻¹`, then `x`, then `c`).
pub(super) fn conjugate(x: &Permutation, c: &Permutation) -> Result<Permutation> {
    c.inverse().compose(x)?.compose(c)
}

/// An element `c ∈ G` with `x^c = y`, or `None`: a transporter search for
/// the cycle digraphs (`c` maps the arcs `v → x(v)` onto the arcs
/// `w → y(w)` iff `y(c(v)) = c(x(v))`, i.e. `y = x^c`), with fixed points
/// coloured instead of carrying loops. The answer is checked.
pub fn conjugating_element(
    g: &PermutationGroup,
    x: &Permutation,
    y: &Permutation,
    config: SearchConfig,
) -> Result<Option<Permutation>> {
    let n = g.degree();
    for p in [x, y] {
        if p.degree() != n {
            return Err(Error::DegreeMismatch {
                expected: n,
                actual: p.degree(),
            });
        }
    }
    if x.cycle_structure() != y.cycle_structure() {
        return Ok(None);
    }
    let digraph = |p: &Permutation| {
        let images = p.images();
        let colors: Vec<u32> = (0..n).map(|v| u32::from(images[v] as usize == v)).collect();
        let arcs: Vec<(u32, u32, u32)> = (0..n as u32)
            .filter(|&v| images[v as usize] != v)
            .map(|v| (v, images[v as usize], 0))
            .collect();
        (colors, arcs)
    };
    let (left, right) = (digraph(x), digraph(y));
    let a = GroupRefiner::new(g);
    let b = ExtraVertexRefiner::digraph_transporter(n, (&left.0, &left.1), (&right.0, &right.1))?;
    let found = SearchProblem::new(n)
        .with_refiner(&a)?
        .with_refiner(&b)?
        .transporter(config)?
        .permutation;
    if let Some(c) = &found {
        if conjugate(x, c)? != *y || !g.contains(c)? {
            return Err(Error::Verification("conjugating element rejected".into()));
        }
    }
    Ok(found)
}

/// Product replacement (Celler, Leedham-Green, Murray, Niemeyer, O'Brien)
/// with an accumulator, seeded deterministically.
pub(super) struct RandomElements {
    pool: Vec<Permutation>,
    accumulator: Permutation,
    state: u64,
}
impl RandomElements {
    pub(super) fn new(g: &PermutationGroup, seed: u64) -> Result<Self> {
        let generators: Vec<Permutation> = g.generators().cloned().collect();
        let mut pool = Vec::new();
        while !generators.is_empty() && pool.len() < generators.len().max(10) {
            pool.extend(generators.iter().cloned());
        }
        let mut random = Self {
            pool,
            accumulator: Permutation::identity(g.degree())?,
            state: seed | 1,
        };
        for _ in 0..50 {
            random.next()?;
        }
        Ok(random)
    }
    pub(super) fn below(&mut self, n: usize) -> usize {
        self.state = self
            .state
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        ((self.state >> 33) % n as u64) as usize
    }
    pub(super) fn next(&mut self) -> Result<Permutation> {
        let r = self.pool.len();
        if r < 2 {
            return Ok(self
                .pool
                .first()
                .cloned()
                .unwrap_or(self.accumulator.clone()));
        }
        let i = self.below(r);
        let mut j = self.below(r - 1);
        if j >= i {
            j += 1;
        }
        let factor = if self.below(2) == 0 {
            self.pool[j].clone()
        } else {
            self.pool[j].inverse()
        };
        self.pool[i] = if self.below(2) == 0 {
            self.pool[i].compose(&factor)?
        } else {
            factor.compose(&self.pool[i])?
        };
        self.accumulator = self.accumulator.compose(&self.pool[i])?;
        Ok(self.accumulator.clone())
    }
}

/// The cycles of `p` of length greater than one.
fn cycles(p: &Permutation) -> Vec<Vec<u32>> {
    let images = p.images();
    let mut seen = vec![false; images.len()];
    let mut out = Vec::new();
    for start in 0..images.len() {
        if seen[start] || images[start] as usize == start {
            continue;
        }
        let mut cycle = Vec::new();
        let mut v = start;
        while !seen[v] {
            seen[v] = true;
            cycle.push(v as u32);
            v = images[v] as usize;
        }
        out.push(cycle);
    }
    out
}
/// `p^e`, cycle by cycle, for an exponent of any size.
fn power(p: &Permutation, e: &GroupOrder) -> Result<Permutation> {
    let mut images = p.images().to_vec();
    for cycle in cycles(p) {
        let shift = e
            .div_rem_u32(cycle.len() as u32)
            .expect("a positive divisor")
            .1 as usize;
        for (i, &v) in cycle.iter().enumerate() {
            images[v as usize] = cycle[(i + shift) % cycle.len()];
        }
    }
    Permutation::new(images)
}
/// The prime factorization of the order of `p` (the lcm of its cycle
/// lengths, so its primes are at most the degree).
fn order_factorization(p: &Permutation) -> Vec<(u32, u32)> {
    let mut exponents: Vec<(u32, u32)> = Vec::new();
    for cycle in cycles(p) {
        let mut len = cycle.len() as u32;
        let mut q = 2;
        while len > 1 {
            if q * q > len {
                q = len;
            }
            let mut a = 0;
            while len % q == 0 {
                len /= q;
                a += 1;
            }
            if a > 0 {
                match exponents.iter_mut().find(|(prime, _)| *prime == q) {
                    Some(entry) => entry.1 = entry.1.max(a),
                    None => exponents.push((q, a)),
                }
            }
            q += 1;
        }
    }
    exponents.sort_unstable();
    exponents
}
/// Every divisor of `Π p^a`.
fn divisors(factors: &[(u32, u32)]) -> Vec<GroupOrder> {
    let mut out = vec![GroupOrder::one()];
    for &(p, a) in factors {
        let mut next = Vec::with_capacity(out.len() * (a as usize + 1));
        for d in &out {
            let mut power = d.clone();
            next.push(power.clone());
            for _ in 0..a {
                power.multiply(p);
                next.push(power.clone());
            }
        }
        out = next;
    }
    out
}
/// The number of permutations of `n` points with cycle type `t` (pairs
/// `(length, count)`, lengths above one): `n! / Π l^m m! / (n - Σ l m)!`.
fn cycle_type_count(n: usize, t: &[(usize, usize)]) -> GroupOrder {
    let mut count = GroupOrder::one();
    for k in 2..=n as u32 {
        count.multiply(k);
    }
    let mut moved = 0;
    let mut denominator = GroupOrder::one();
    for &(l, m) in t {
        moved += l * m;
        for i in 1..=m as u32 {
            denominator.multiply(l as u32);
            denominator.multiply(i);
        }
    }
    for k in 2..=(n - moved) as u32 {
        denominator.multiply(k);
    }
    count.div_exact(&denominator).expect("a multinomial count")
}

/// The classes of `g` as orbits of its `elements` under conjugation by the
/// generators, the identity first and the others in order of first
/// element. Centralizers come from the engine's search, except in an
/// abelian group, where every centralizer is the group.
fn classes_by_enumeration(
    g: &PermutationGroup,
    elements: Vec<Permutation>,
    options: &AutomorphismOptions,
) -> Result<Vec<ConjugacyClass>> {
    let n = g.degree();
    let index: HashMap<&[u32], usize> = elements
        .iter()
        .enumerate()
        .map(|(i, p)| (p.images(), i))
        .collect();
    let generators: Vec<Permutation> = g.generators().cloned().collect();
    let abelian = generators.iter().all(|a| {
        generators
            .iter()
            .all(|b| a.compose(b).ok() == b.compose(a).ok())
    });
    let identity = index[Permutation::identity(n)?.images()];
    let mut seen = vec![false; elements.len()];
    let mut starts = vec![identity];
    starts.extend((0..elements.len()).filter(|&i| i != identity));
    let mut classes = Vec::new();
    let order = g.order();
    for start in starts {
        if seen[start] {
            continue;
        }
        caylex_core::resources::checkpoint()?;
        seen[start] = true;
        let mut size = 1u128;
        if !abelian {
            let mut queue = vec![start];
            while let Some(x) = queue.pop() {
                for s in &generators {
                    let y = index[conjugate(&elements[x], s)?.images()];
                    if !std::mem::replace(&mut seen[y], true) {
                        size += 1;
                        queue.push(y);
                    }
                }
            }
        }
        let representative = elements[start].clone();
        let centralizer_group = if abelian || representative.is_identity() {
            g.clone()
        } else {
            let cyclic = PermutationGroup::new(n, vec![representative.clone()])?;
            centralizer(g, &cyclic, options.search)?.group
        };
        let size = GroupOrder::from_u128(size);
        let mut check = size.clone();
        check.multiply_order(&centralizer_group.order());
        if check != order {
            return Err(Error::Verification(
                "|class| · |centralizer| differs from |G|".into(),
            ));
        }
        classes.push(ConjugacyClass {
            element_order: representative.order(),
            representative,
            centralizer: centralizer_group,
            size,
        });
    }
    Ok(classes)
}

/// Up to this many known classes of a cycle type, candidates of that type
/// are identified by transporter tests; beyond it, by canonical codes.
const TRANSPORTER_CLASSES: usize = 3;

struct TypeEntry {
    known: GroupOrder,
    bound: GroupOrder,
    classes: Vec<usize>,
    by_code: bool,
}

/// The cycle digraph of `p` (arcs `v → p(v)`, fixed points coloured
/// instead of carrying loops): `c` maps it onto that of `q` iff `q = p^c`.
fn cycle_digraph(p: &Permutation) -> Result<ColoredDigraph> {
    let images = p.images();
    let colors: Vec<u32> = (0..images.len())
        .map(|v| u32::from(images[v] as usize == v))
        .collect();
    let arcs: Vec<(u32, u32, u32)> = (0..images.len() as u32)
        .filter(|&v| images[v as usize] != v)
        .map(|v| (v, images[v as usize], 0))
        .collect();
    ColoredDigraph::new(colors, &arcs)
}

/// The conjugacy classes of `g`, the identity first.
///
/// **Candidates.** Random elements `x` and, alternately, products `r c` of a
/// known representative `r` with a random `c ∈ C_G(r)` (these reach classes
/// sharing cycles with known ones, which random elements rarely hit), and
/// all powers `x^d` with `d` dividing the order, one per cycle type.
///
/// **Identification.** A candidate whose cycle type is saturated (the known
/// classes of that type account for every permutation of that type in
/// `Sym(n)`) is known. Otherwise, while its type has at most
/// [`TRANSPORTER_CLASSES`] known classes, transporter tests against them
/// decide (and a centralizer search follows for a new class); beyond that,
/// one canonical search of its cycle digraph relative to `G` gives a code
/// that is equal exactly for `G`-conjugates, and the stabilizer, which is
/// the centralizer.
///
/// The list is returned only when the class sizes add up to `|G|`; after
/// `max_samples` samples without that, it is an error.
///
/// **Small groups.** When `|G| ≤ max_class_enumeration`, the group is
/// enumerated and the classes are its orbits under conjugation by the
/// generators (exact, with no sampling): this covers abelian groups and
/// `p`-groups, whose many small classes random search finds slowly.
pub fn conjugacy_classes(
    g: &PermutationGroup,
    options: &AutomorphismOptions,
) -> Result<Vec<ConjugacyClass>> {
    let _scope = caylex_core::ResourceScope::enter(options.search.resource_limits())?;
    if let Some(elements) = g.elements(options.max_class_enumeration)? {
        return classes_by_enumeration(g, elements, options);
    }
    let n = g.degree();
    let order = g.order();
    let mut classes = vec![ConjugacyClass {
        representative: Permutation::identity(n)?,
        centralizer: g.clone(),
        size: GroupOrder::one(),
        element_order: GroupOrder::one(),
    }];
    let mut total = GroupOrder::one();
    // Per cycle type: the size of its known classes, that of the type in
    // Sym(n), its classes, and whether they are identified by codes.
    let mut by_type: HashMap<Vec<(usize, usize)>, TypeEntry> = HashMap::new();
    let mut codes: HashMap<Vec<u64>, usize> = HashMap::new();
    let mut random = RandomElements::new(g, options.seed)?;
    let mut local: Vec<Option<RandomElements>> = vec![None];
    let mut samples = 0usize;
    while total != order {
        if samples == options.max_samples {
            return Err(Error::InvalidConstraint(format!(
                "{} classes found after {samples} random elements, but they do not cover the group",
                classes.len()
            )));
        }
        samples += 1;
        caylex_core::resources::checkpoint()?;
        let x = if samples % 2 == 0 && classes.len() > 1 {
            let i = 1 + random.below(classes.len() - 1);
            if local[i].is_none() {
                local[i] = Some(RandomElements::new(
                    &classes[i].centralizer,
                    options.seed ^ i as u64,
                )?);
            }
            let c = local[i].as_mut().expect("created above").next()?;
            classes[i].representative.compose(&c)?
        } else {
            random.next()?
        };
        let mut tried = Vec::new();
        for d in divisors(&order_factorization(&x)) {
            let y = power(&x, &d)?;
            let key = y.cycle_structure();
            if key.is_empty() || tried.contains(&key) {
                continue;
            }
            tried.push(key.clone());
            let entry = by_type.entry(key.clone()).or_insert_with(|| TypeEntry {
                known: GroupOrder::zero(),
                bound: cycle_type_count(n, &key),
                classes: Vec::new(),
                by_code: false,
            });
            if entry.known == entry.bound {
                continue;
            }
            // Few classes of the type: a transporter test against each,
            // which stops at the first conjugate. Many: canonical codes,
            // one search per candidate whatever the number of classes.
            let (new, centralizer_group) = if entry.by_code {
                let canonical = canonical_in_group(g, &cycle_digraph(&y)?, options.search)?;
                if codes.contains_key(&canonical.canonical_code) {
                    continue;
                }
                (Some(canonical.canonical_code), canonical.stabilizer)
            } else {
                let mut found = false;
                for &c in &entry.classes {
                    if conjugating_element(g, &classes[c].representative, &y, options.search)?
                        .is_some()
                    {
                        found = true;
                        break;
                    }
                }
                if found {
                    continue;
                }
                let cyclic = PermutationGroup::new(n, vec![y.clone()])?;
                (None, centralizer(g, &cyclic, options.search)?.group)
            };
            let size = order
                .div_exact(&centralizer_group.order())
                .ok_or_else(|| Error::Verification("centralizer order does not divide".into()))?;
            total.add_order(&size);
            if total > order {
                return Err(Error::Verification(
                    "class sizes exceed the group order".into(),
                ));
            }
            let index = classes.len();
            if let Some(code) = new {
                codes.insert(code, index);
            }
            local.push(None);
            classes.push(ConjugacyClass {
                element_order: y.order(),
                representative: y,
                centralizer: centralizer_group,
                size: size.clone(),
            });
            let entry = by_type.get_mut(&key).expect("inserted above");
            entry.known.add_order(&size);
            entry.classes.push(index);
            if !entry.by_code && entry.classes.len() > TRANSPORTER_CLASSES {
                entry.by_code = true;
                for &c in &entry.classes {
                    let digraph = cycle_digraph(&classes[c].representative)?;
                    let code = canonical_in_group(g, &digraph, options.search)?.canonical_code;
                    codes.insert(code, c);
                }
            }
        }
    }
    Ok(classes)
}
