//! Isomorphisms and automorphism groups by a search over the images of a
//! short generating tuple, for groups whose `Y` is too large for the
//! structure on `Y × Y`. Memory is linear in `|Y|`.
//!
//! **Candidates.** Let `(y_1, …, y_k) ⊆ Y_G` generate `G`. An isomorphism
//! `φ: G → H` is determined by `h_i = φ(y_i)`, and `h_i ∈ Y_H` must agree
//! with `y_i` in every invariant used here: the class invariant `κ`, the
//! orders of `y_j y_i`, `y_j y_i⁻¹` and `[y_j, y_i]` for `j < i`, and whether
//! `y_i ∈ ⟨y_1, …, y_{i−1}⟩`. A full tuple is accepted iff `y_i ↦ h_i`
//! extends to a homomorphism (the graph test) and the `h_i` generate `H`.
//!
//! **Isomorphism (first success).** Composing with inner automorphisms of
//! `H` moves `h_1` to its class representative, and then, with `h_1, …,
//! h_{i−1}` fixed, moves `h_i` within its orbit under
//! `C = C_H(h_1, …, h_{i−1})`; the candidates of a level are invariant
//! under `C`. So if a completion exists, one exists through the first
//! candidate of each `C`-orbit, and a depth-first search over orbit
//! representatives finds one or proves there is none.
//!
//! **Automorphisms (Sims's method).** Take the tuple's points as a base of
//! `Aut(G)` acting on `Y`. For `i = k, …, 1` (deepest first), let `F_i` be
//! the automorphisms found so far (all found at levels `≥ i`, so they fix
//! `y_1, …, y_{i−1}`) together with conjugation by `C_G(y_1, …, y_{i−1})`.
//! A candidate `h` for `y_i` outside the orbit of `y_i` under `⟨F_i⟩` gets
//! the search above for one automorphism fixing `y_1, …, y_{i−1}` and
//! sending `y_i` to `h`, which then joins `F_i`. Every automorphism fixing
//! the prefix sends `y_i` to an admissible candidate, so at the end the
//! orbit of `y_i` under `⟨F_i⟩ ⊆ Aut(G)_{(y_1, …, y_{i−1})}` is the whole
//! basic orbit `Δ_i`, and `|Aut(G)| = Π |Δ_i|`. The orbits are plain orbit
//! computations; one stabilizer chain is built at the end, certified by
//! that order. Each automorphism found at least doubles the group it joins,
//! so a large `Out(G)` (`GL(k, 2)` for `C2^k`) costs searches in proportion
//! to the basic orbits, not to `|Out(G)|`.
use super::AutomorphismOptions;
use super::frame::{Enumeration, Frame};
use caylex_bsgs::PermutationGroup;
use caylex_core::{Error, GroupOrder, Result};
use caylex_permutation::Permutation;

/// Random pairs tried for a generating tuple of length three.
const THREE_TRIES: usize = 256;

/// A short generating tuple of `G` inside `Y` (the search's width grows
/// with each element): the representative of a class whose `κ` is shared
/// by the fewest classes, then if possible one more element (tried in the
/// classes of smallest total size first), else two more (random pairs),
/// else elements added until they generate.
pub(super) fn short_tuple(frame: &Frame) -> Result<Vec<u32>> {
    let n = frame.group.degree();
    let order = frame.group.order();
    let count = |k: &super::frame::Kappa| frame.classes.iter().filter(|(_, c)| c == k).count();
    let first = (0..frame.classes.len())
        .min_by_key(|&c| {
            (
                count(&frame.classes[c].1),
                frame.classes[c].0.size.clone(),
                c,
            )
        })
        .ok_or_else(|| Error::Verification("an empty Y".into()))?;
    let y1 = frame.roots[first];
    let span = |t: &[u32]| {
        PermutationGroup::new(
            n,
            t.iter()
                .map(|&y| frame.points[y as usize].clone())
                .collect(),
        )
    };
    if span(&[y1])?.order() == order {
        return Ok(vec![y1]);
    }
    let mut by_size: Vec<usize> = (0..frame.classes.len()).collect();
    by_size.sort_by_key(|&c| (frame.classes[c].0.size.clone(), c));
    for c in by_size {
        let start = frame.roots[c] as usize;
        let end = frame.roots.get(c + 1).map_or(frame.size(), |&r| r as usize);
        let step = ((end - start) / 64).max(1);
        for y in (start..end).step_by(step) {
            if span(&[y1, y as u32])?.order() == order {
                return Ok(vec![y1, y as u32]);
            }
        }
    }
    // Three: pseudo-random pairs from Y with the first fixed.
    let size = frame.size();
    let mut state = 0x9E37_79B9_7F4A_7C15u64;
    let mut below = |m: usize| {
        state = state
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        ((state >> 33) % m as u64) as u32
    };
    for _ in 0..THREE_TRIES {
        let (a, b) = (below(size), below(size));
        if span(&[y1, a, b])?.order() == order {
            return Ok(vec![y1, a, b]);
        }
    }
    let mut tuple = vec![y1];
    let mut group = span(&tuple)?;
    for y in 0..size as u32 {
        if group.order() == order {
            break;
        }
        if !group.contains(&frame.points[y as usize])? {
            tuple.push(y);
            group = span(&tuple)?;
        }
    }
    Ok(tuple)
}

/// The order of a permutation given by its images: the lcm of its cycle
/// lengths, in `u128` while it fits.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Order {
    Small(u128),
    Big(GroupOrder),
}
fn order_of(images: &[u32], seen: &mut Vec<bool>) -> Order {
    seen.clear();
    seen.resize(images.len(), false);
    let mut order = 1u128;
    for start in 0..images.len() {
        if seen[start] {
            continue;
        }
        let mut length = 0u128;
        let mut v = start;
        while !seen[v] {
            seen[v] = true;
            length += 1;
            v = images[v] as usize;
        }
        let (mut a, mut b) = (order, length);
        while b != 0 {
            (a, b) = (b, a % b);
        }
        match (order / a).checked_mul(length) {
            Some(lcm) => order = lcm,
            None => {
                return Order::Big(
                    Permutation::new(images.to_vec())
                        .expect("a permutation")
                        .order(),
                );
            }
        }
    }
    Order::Small(order)
}

/// Orders of `a b`, `a b⁻¹` and the commutator `a⁻¹ b⁻¹ a b`, given the
/// inverses; `scratch` holds the products.
type WordOrders = [Order; 3];
fn word_orders(
    (a, a_inv): (&[u32], &[u32]),
    (b, b_inv): (&[u32], &[u32]),
    scratch: &mut (Vec<u32>, Vec<bool>),
) -> WordOrders {
    let (product, seen) = scratch;
    product.clear();
    product.extend(a.iter().map(|&x| b[x as usize]));
    let ab = order_of(product, seen);
    product.clear();
    product.extend(a.iter().map(|&x| b_inv[x as usize]));
    let ab_inv = order_of(product, seen);
    // x ↦ b(a(b⁻¹(a⁻¹(x)))).
    product.clear();
    product.extend(
        a_inv
            .iter()
            .map(|&x| b[a[b_inv[x as usize] as usize] as usize]),
    );
    let commutator = order_of(product, seen);
    [ab, ab_inv, commutator]
}

/// The search from `left` (with `enumeration` over a short tuple) to
/// `right` (see the module documentation).
pub(super) struct TupleSearch<'a> {
    left: &'a Frame,
    enumeration: &'a Enumeration,
    right: &'a Frame,
    options: &'a AutomorphismOptions,
    /// `words[i][j]`: the word invariants of `(y_j, y_i)`, `j < i`.
    words: Vec<Vec<WordOrders>>,
    /// Whether `y_i ∈ ⟨y_1, …, y_{i−1}⟩`.
    redundant: Vec<bool>,
    leaves: usize,
}

impl<'a> TupleSearch<'a> {
    pub(super) fn new(
        left: &'a Frame,
        enumeration: &'a Enumeration,
        right: &'a Frame,
        options: &'a AutomorphismOptions,
    ) -> Result<Self> {
        let tuple: Vec<&Permutation> = enumeration
            .tuple
            .iter()
            .map(|&t| &left.points[t as usize])
            .collect();
        let mut words = Vec::with_capacity(tuple.len());
        let mut redundant = Vec::with_capacity(tuple.len());
        let mut scratch = (Vec::new(), Vec::new());
        let inverses: Vec<Permutation> = tuple.iter().map(|p| p.inverse()).collect();
        for i in 0..tuple.len() {
            words.push(
                (0..i)
                    .map(|j| {
                        word_orders(
                            (tuple[j].images(), inverses[j].images()),
                            (tuple[i].images(), inverses[i].images()),
                            &mut scratch,
                        )
                    })
                    .collect::<Vec<_>>(),
            );
            let prefix = PermutationGroup::new(
                left.group.degree(),
                tuple[..i].iter().map(|&p| p.clone()).collect(),
            )?;
            redundant.push(prefix.contains(tuple[i])?);
        }
        Ok(Self {
            left,
            enumeration,
            right,
            options,
            words,
            redundant,
            leaves: 0,
        })
    }
    fn length(&self) -> usize {
        self.enumeration.tuple.len()
    }

    /// The orbits of `centralizer` on `Y_H` by conjugation, as a
    /// union-find forest. Central generators act trivially and are skipped.
    fn orbits(&self, centralizer: &PermutationGroup) -> Result<Vec<u32>> {
        let size = self.right.size();
        let mut parent: Vec<u32> = (0..size as u32).collect();
        let generators: Vec<&Permutation> = self.right.group.generators().collect();
        for c in centralizer.generators() {
            if generators
                .iter()
                .all(|g| g.compose(c).ok() == c.compose(g).ok())
            {
                continue;
            }
            for y in 0..size as u32 {
                caylex_core::resources::checkpoint()?;
                let image = super::classes::conjugate(&self.right.points[y as usize], c)?;
                let z = self.right.lookup(&image).ok_or_else(|| {
                    Error::Verification("Y is not closed under conjugation".into())
                })?;
                let (a, b) = (root(&mut parent, y), root(&mut parent, z));
                if a != b {
                    parent[a.max(b) as usize] = a.min(b);
                }
            }
        }
        Ok(parent)
    }

    /// Whether the point `h` of `Y_H` passes every invariant after `prefix`
    /// (its inverses `prefix_inv`, its span `span`).
    fn admissible(
        &self,
        prefix: &[Permutation],
        prefix_inv: &[Permutation],
        span: &PermutationGroup,
        h: u32,
        scratch: &mut (Vec<u32>, Vec<bool>),
    ) -> Result<bool> {
        let level = prefix.len();
        if self.right.kappa_of(h) != self.left.kappa_of(self.enumeration.tuple[level]) {
            return Ok(false);
        }
        let candidate = &self.right.points[h as usize];
        let inverse = candidate.inverse();
        for (j, expected) in self.words[level].iter().enumerate() {
            let orders = word_orders(
                (prefix[j].images(), prefix_inv[j].images()),
                (candidate.images(), inverse.images()),
                scratch,
            );
            if orders != *expected {
                return Ok(false);
            }
        }
        Ok(span.contains(candidate)? == self.redundant[level])
    }

    /// Every admissible point after `prefix`, in point order.
    fn candidates(&self, prefix: &[Permutation]) -> Result<Vec<u32>> {
        let span = PermutationGroup::new(self.right.group.degree(), prefix.to_vec())?;
        let inverses: Vec<Permutation> = prefix.iter().map(Permutation::inverse).collect();
        let mut scratch = (Vec::new(), Vec::new());
        let mut out = Vec::new();
        for h in 0..self.right.size() as u32 {
            caylex_core::resources::checkpoint()?;
            if self.admissible(prefix, &inverses, &span, h, &mut scratch)? {
                out.push(h);
            }
        }
        Ok(out)
    }

    fn accept(&mut self, images: &[Permutation]) -> Result<bool> {
        self.leaves += 1;
        if self.leaves > self.options.max_leaves {
            return Err(Error::InvalidConstraint(format!(
                "more than {} candidate tuples in the tuple search",
                self.options.max_leaves
            )));
        }
        Ok(self
            .left
            .is_homomorphism(self.enumeration, self.right, images)?
            && PermutationGroup::new(self.right.group.degree(), images.to_vec())?.order()
                == self.right.group.order())
    }

    /// A completion of `prefix` to an isomorphism, `centralizer` being
    /// `C_H(prefix)`, or `None`: depth first, over the first admissible point
    /// of each orbit of the centralizer, generated lazily.
    fn complete(
        &mut self,
        prefix: &mut Vec<Permutation>,
        centralizer: &PermutationGroup,
    ) -> Result<Option<Vec<Permutation>>> {
        if prefix.len() == self.length() {
            return Ok(self.accept(prefix)?.then(|| prefix.clone()));
        }
        let mut parent = self.orbits(centralizer)?;
        let span = PermutationGroup::new(self.right.group.degree(), prefix.clone())?;
        let inverses: Vec<Permutation> = prefix.iter().map(Permutation::inverse).collect();
        let mut scratch = (Vec::new(), Vec::new());
        let mut taken = vec![false; self.right.size()];
        for h in 0..self.right.size() as u32 {
            caylex_core::resources::checkpoint()?;
            let r = root(&mut parent, h);
            if taken[r as usize] || !self.admissible(prefix, &inverses, &span, h, &mut scratch)? {
                continue;
            }
            taken[r as usize] = true;
            let candidate = self.right.points[h as usize].clone();
            let cyclic = PermutationGroup::new(candidate.degree(), vec![candidate.clone()])?;
            let next = crate::centralizer(centralizer, &cyclic, self.options.search)?.group;
            prefix.push(candidate);
            let found = self.complete(prefix, &next)?;
            prefix.pop();
            if found.is_some() {
                return Ok(found);
            }
        }
        Ok(None)
    }

    /// The images of the tuple under an isomorphism, or `None`.
    pub(super) fn isomorphism(&mut self) -> Result<Option<Vec<Permutation>>> {
        let kappa = self.left.kappa_of(self.enumeration.tuple[0]).clone();
        for (c, (class, k)) in self.right.classes.iter().enumerate() {
            if *k != kappa {
                continue;
            }
            let mut prefix = vec![self.right.points[self.right.roots[c] as usize].clone()];
            if let Some(found) = self.complete(&mut prefix, &class.centralizer)? {
                return Ok(Some(found));
            }
        }
        Ok(None)
    }

    /// `Aut(G)` on `Y` by Sims's method (see the module documentation),
    /// with `inner` (`Inn(G)` on `Y`) among the generators. Requires
    /// `right` to be `left`.
    pub(super) fn automorphisms(&mut self, inner: &PermutationGroup) -> Result<PermutationGroup> {
        let base: Vec<u32> = self.enumeration.tuple.clone();
        let tuple: Vec<Permutation> = base
            .iter()
            .map(|&t| self.left.points[t as usize].clone())
            .collect();
        // Automorphisms found, as maps of `Y`; those found at levels `≥ i`
        // fix `y_1, …, y_{i−1}`.
        let mut found: Vec<Vec<u32>> = Vec::new();
        let mut order = GroupOrder::one();
        for i in (0..base.len()).rev() {
            let prefix = &tuple[..i];
            // C_G(y_1, …, y_{i−1}), whose conjugations also fix the prefix.
            let mut centralizer = self.left.group.clone();
            for y in prefix {
                let cyclic = PermutationGroup::new(y.degree(), vec![y.clone()])?;
                centralizer = crate::centralizer(&centralizer, &cyclic, self.options.search)?.group;
            }
            let mut fixing: Vec<Vec<u32>> = centralizer
                .generators()
                .map(|c| {
                    (0..self.left.size())
                        .map(|y| {
                            let image = super::classes::conjugate(&self.left.points[y], c)?;
                            self.left.lookup(&image).ok_or_else(|| {
                                Error::Verification("Y is not closed under conjugation".into())
                            })
                        })
                        .collect::<Result<Vec<u32>>>()
                })
                .collect::<Result<_>>()?;
            fixing.extend(found.iter().cloned());
            let mut orbit = orbit_of(base[i], &fixing, self.left.size());
            for h in self.candidates(prefix)? {
                if orbit[h as usize] {
                    continue;
                }
                let candidate = self.left.points[h as usize].clone();
                let cyclic = PermutationGroup::new(candidate.degree(), vec![candidate.clone()])?;
                let next = crate::centralizer(&centralizer, &cyclic, self.options.search)?.group;
                let mut images = prefix.to_vec();
                images.push(candidate);
                let Some(images) = self.complete(&mut images, &next)? else {
                    continue;
                };
                let map = self
                    .left
                    .map_on_points(self.enumeration, self.left, &images)?
                    .ok_or_else(|| Error::Verification("an automorphism leaves Y".into()))?;
                found.push(map.clone());
                fixing.push(map);
                orbit = orbit_of(base[i], &fixing, self.left.size());
            }
            order.multiply_u128(orbit.iter().filter(|&&x| x).count() as u128);
        }
        // The basic orbits found are the true ones, so their product is
        // `|Aut(G)|`; it certifies the chain built once here.
        let mut generators: Vec<Permutation> = inner.generators().cloned().collect();
        for map in found {
            generators.push(Permutation::new(map)?);
        }
        PermutationGroup::with_base_and_exact_order(
            self.left.size(),
            generators,
            &base,
            Some(&order),
        )
    }
}

/// Membership in the orbit of `point` under the maps `generators`.
fn orbit_of(point: u32, generators: &[Vec<u32>], size: usize) -> Vec<bool> {
    let mut member = vec![false; size];
    member[point as usize] = true;
    let mut queue = vec![point];
    while let Some(x) = queue.pop() {
        for g in generators {
            let y = g[x as usize];
            if !std::mem::replace(&mut member[y as usize], true) {
                queue.push(y);
            }
        }
    }
    member
}

fn root(parent: &mut [u32], mut x: u32) -> u32 {
    while parent[x as usize] != x {
        parent[x as usize] = parent[parent[x as usize] as usize];
        x = parent[x as usize];
    }
    x
}
