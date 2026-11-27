//! Isomorphisms by a search over the images of a short generating tuple,
//! modulo inner automorphisms (the method of Hulpke's "Morpheus"), for
//! groups whose `Y` is too large for the structure on `Y × Y`.
//!
//! Let `(y_1, …, y_k) ⊆ Y_G` generate `G`. An isomorphism `φ: G → H` is
//! determined by `h_i = φ(y_i)`, where `h_i ∈ Y_H` has the class invariant
//! `κ(y_i)` and every word invariant used here agrees: the orders of
//! `y_j y_i`, `y_j y_i⁻¹` and `[y_j, y_i]` for `j < i`. Composing with inner automorphisms
//! of `H` moves `h_1` to its class representative, and then, with `h_1, …,
//! h_{i-1}` fixed, moves `h_i` within its orbit under the centralizer
//! `C_H(h_1, …, h_{i-1})`. Taking at each level one candidate per orbit
//! therefore visits exactly one tuple per orbit of `Inn(H)` on the valid
//! tuples: for `H = G`, one per coset of `Inn(G)` in `Aut(G)`. A leaf is
//! accepted iff `y_i ↦ h_i` extends to a homomorphism (the graph test) and
//! the `h_i` generate `H`.
//!
//! The cost is about `|Y|` invariant tests per node plus one centralizer
//! and one orbit computation per inner node, and grows with `|Out(G)|`
//! (one leaf per outer class); groups with very large `Out` (elementary
//! abelian groups) belong to the partition backtrack on `Y × Y`.
use super::AutomorphismOptions;
use super::frame::{Enumeration, Frame};
use crate::centralizer;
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

/// The search of the module documentation from `left` (with `enumeration`
/// over a short tuple) to `right`. `visit` receives the images of the tuple
/// at every accepted leaf and returns whether to continue.
pub(super) fn search(
    left: &Frame,
    enumeration: &Enumeration,
    right: &Frame,
    options: &AutomorphismOptions,
    visit: &mut dyn FnMut(Vec<Permutation>) -> Result<bool>,
) -> Result<()> {
    let tuple: Vec<&Permutation> = enumeration
        .tuple
        .iter()
        .map(|&t| &left.points[t as usize])
        .collect();
    // Word invariants of the tuple: orders of y_j y_i and y_j y_i⁻¹, j < i.
    let mut words: Vec<Vec<WordOrders>> = Vec::with_capacity(tuple.len());
    for i in 0..tuple.len() {
        let mut row = Vec::with_capacity(i);
        for j in 0..i {
            row.push(word_orders(tuple[j], tuple[i])?);
        }
        words.push(row);
    }
    let mut state = Search {
        left,
        enumeration,
        right,
        words,
        leaves: 0,
        max_leaves: options.max_leaves,
        options,
        images: Vec::with_capacity(tuple.len()),
    };
    let kappa = left.kappa_of(enumeration.tuple[0]).clone();
    for (c, (class, k)) in right.classes.iter().enumerate() {
        if *k != kappa {
            continue;
        }
        state
            .images
            .push(right.points[right.roots[c] as usize].clone());
        let go_on = state.descend(1, &class.centralizer, visit)?;
        state.images.pop();
        if !go_on {
            return Ok(());
        }
    }
    Ok(())
}

/// Orders of `a b`, `a b⁻¹` and the commutator `a⁻¹ b⁻¹ a b`.
fn word_orders(a: &Permutation, b: &Permutation) -> Result<WordOrders> {
    let commutator = a.inverse().compose(&b.inverse())?.compose(a)?.compose(b)?;
    Ok((
        a.compose(b)?.order(),
        a.compose(&b.inverse())?.order(),
        commutator.order(),
    ))
}
type WordOrders = (GroupOrder, GroupOrder, GroupOrder);

struct Search<'a> {
    left: &'a Frame,
    enumeration: &'a Enumeration,
    right: &'a Frame,
    words: Vec<Vec<WordOrders>>,
    leaves: usize,
    max_leaves: usize,
    options: &'a AutomorphismOptions,
    images: Vec<Permutation>,
}

impl Search<'_> {
    /// Chooses the image of `y_level` with the earlier images fixed and
    /// `centralizer` their centralizer in `H`; returns whether to continue.
    fn descend(
        &mut self,
        level: usize,
        centralizer_so_far: &PermutationGroup,
        visit: &mut dyn FnMut(Vec<Permutation>) -> Result<bool>,
    ) -> Result<bool> {
        if level == self.enumeration.tuple.len() {
            return self.leaf(visit);
        }
        let kappa = self.left.kappa_of(self.enumeration.tuple[level]).clone();
        let size = self.right.size();
        // Orbits of the centralizer on `Y_H`, by union-find.
        let mut parent: Vec<u32> = (0..size as u32).collect();
        fn root(parent: &mut [u32], mut x: u32) -> u32 {
            while parent[x as usize] != x {
                parent[x as usize] = parent[parent[x as usize] as usize];
                x = parent[x as usize];
            }
            x
        }
        for c in centralizer_so_far.generators() {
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
        let mut taken = vec![false; size];
        for h in 0..size as u32 {
            if *self.right.kappa_of(h) != kappa {
                continue;
            }
            let r = root(&mut parent, h);
            if taken[r as usize] {
                continue;
            }
            let candidate = &self.right.points[h as usize];
            let mut matches = true;
            for (j, expected) in self.words[level].iter().enumerate() {
                if word_orders(&self.images[j], candidate)? != *expected {
                    matches = false;
                    break;
                }
            }
            if !matches {
                continue;
            }
            taken[r as usize] = true;
            self.images.push(candidate.clone());
            let go_on = if level + 1 == self.enumeration.tuple.len() {
                self.leaf(visit)?
            } else {
                let cyclic = PermutationGroup::new(candidate.degree(), vec![candidate.clone()])?;
                let next = centralizer(centralizer_so_far, &cyclic, self.options.search)?.group;
                self.descend(level + 1, &next, visit)?
            };
            self.images.pop();
            if !go_on {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn leaf(&mut self, visit: &mut dyn FnMut(Vec<Permutation>) -> Result<bool>) -> Result<bool> {
        self.leaves += 1;
        if self.leaves > self.max_leaves {
            return Err(Error::InvalidConstraint(format!(
                "more than {} candidate tuples; the group's Out is too large for the tuple search",
                self.max_leaves
            )));
        }
        let images = self.images.clone();
        if !self
            .left
            .is_homomorphism(self.enumeration, self.right, &images)?
        {
            return Ok(true);
        }
        let span = PermutationGroup::new(self.right.group.degree(), images.clone())?;
        if span.order() != self.right.group.order() {
            return Ok(true);
        }
        visit(images)
    }
}
