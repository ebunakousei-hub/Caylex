//! The invariant generating set `Y` of a group, its enumerations by
//! conjugation, the exact extension test, and the ternary structure on `Y`.
use super::AutomorphismOptions;
use super::classes::{ConjugacyClass, conjugacy_classes, conjugate};
use caylex_bsgs::PermutationGroup;
use caylex_core::{Error, GroupOrder, Result};
use caylex_graph::{BijectiveRows, Operation, TernaryStructure};
use caylex_permutation::Permutation;
use std::collections::HashMap;

/// The invariant `κ = (element order, class size)` of a class.
pub(super) type Kappa = (GroupOrder, GroupOrder);

/// `Y` for one group (see the module documentation of `automorphism`).
pub(super) struct Frame {
    pub(super) group: PermutationGroup,
    /// The values of `κ` in `Y`, sorted.
    pub(super) kappas: Vec<Kappa>,
    /// `(κ, number of classes)` over all non-identity classes, sorted: an
    /// isomorphism invariant.
    pub(super) class_invariants: Vec<(Kappa, usize)>,
    /// The classes in `Y`, with their `κ`.
    pub(super) classes: Vec<(ConjugacyClass, Kappa)>,
    pub(super) points: Vec<Permutation>,
    pub(super) index: HashMap<Vec<u32>, u32>,
    /// The class (in `classes`) of each point.
    pub(super) class_of: Vec<u32>,
    /// The point of each class representative.
    pub(super) roots: Vec<u32>,
}

/// An enumeration of `Y` by conjugation with a generating tuple `T ⊆ Y`:
/// every point is a class representative or `p^t` for an earlier `p` and
/// some `t ∈ T`.
pub(super) struct Enumeration {
    pub(super) tuple: Vec<u32>,
    /// `(p, j)` with `y = p^{t_j}`, or `None` for a representative.
    pub(super) parent: Vec<Option<(u32, u32)>>,
    /// Points, parents before children.
    pub(super) order: Vec<u32>,
    /// `G` rebuilt with the elements of `T` as its input generators, so that
    /// straight-line programs refer to `T`.
    pub(super) source: PermutationGroup,
}

impl Frame {
    /// Classes, the choice of `Y` by the `κ` rule, and `Y` itself, which must
    /// have at most `max_points` elements unless `unbounded`.
    pub(super) fn new(
        g: &PermutationGroup,
        options: &AutomorphismOptions,
        max_points: usize,
    ) -> Result<Self> {
        let n = g.degree();
        let order = g.order();
        let all = conjugacy_classes(g, options)?;
        let mut groups: Vec<(Kappa, Vec<usize>, GroupOrder)> = Vec::new();
        for (i, class) in all.iter().enumerate().skip(1) {
            let kappa = (class.element_order.clone(), class.size.clone());
            match groups.iter_mut().find(|(k, _, _)| *k == kappa) {
                Some((_, members, total)) => {
                    members.push(i);
                    total.add_order(&class.size);
                }
                None => groups.push((kappa, vec![i], class.size.clone())),
            }
        }
        let mut class_invariants: Vec<(Kappa, usize)> = groups
            .iter()
            .map(|(k, m, _)| (k.clone(), m.len()))
            .collect();
        class_invariants.sort_unstable();
        groups.sort_unstable_by(|a, b| (&a.2, &a.0).cmp(&(&b.2, &b.0)));
        // The first single value of κ (by total size, then value) whose
        // classes generate, or else the values accumulated in that order
        // until they do. This reads only κ, so isomorphic groups choose
        // corresponding sets.
        let generates = |chosen: &[usize]| -> Result<bool> {
            let reps: Vec<Permutation> = chosen
                .iter()
                .flat_map(|&k| groups[k].1.iter().map(|&c| all[c].representative.clone()))
                .collect();
            Ok(g.normal_closure(&PermutationGroup::new(n, reps)?)?.order() == order)
        };
        let mut chosen = Vec::new();
        if order != GroupOrder::one() {
            for k in 0..groups.len() {
                if generates(&[k])? {
                    chosen.push(k);
                    break;
                }
            }
            if chosen.is_empty() {
                for k in 0..groups.len() {
                    chosen.push(k);
                    if generates(&chosen)? {
                        break;
                    }
                }
            }
        }
        let mut size = GroupOrder::zero();
        for &k in &chosen {
            size.add_order(&groups[k].2);
        }
        let size = size
            .to_u128()
            .filter(|&s| s <= max_points as u128)
            .ok_or_else(|| {
                Error::InvalidConstraint(format!(
                    "the invariant generating set Y has {size} elements, above {max_points}"
                ))
            })? as usize;
        let mut kappas: Vec<Kappa> = chosen.iter().map(|&k| groups[k].0.clone()).collect();
        kappas.sort_unstable();
        // Enumerate each class by conjugating with the generators of `G`.
        let mut classes = Vec::new();
        let mut points: Vec<Permutation> = Vec::with_capacity(size);
        let mut index: HashMap<Vec<u32>, u32> = HashMap::with_capacity(size);
        let mut class_of = Vec::with_capacity(size);
        let mut roots = Vec::new();
        let generators: Vec<Permutation> = g.generators().cloned().collect();
        for &k in &chosen {
            for &c in &groups[k].1 {
                let class = classes.len() as u32;
                classes.push((all[c].clone(), groups[k].0.clone()));
                let start = points.len();
                roots.push(start as u32);
                index.insert(all[c].representative.images().to_vec(), start as u32);
                points.push(all[c].representative.clone());
                class_of.push(class);
                let mut head = start;
                while head < points.len() {
                    caylex_core::resources::checkpoint()?;
                    for s in &generators {
                        let y = conjugate(&points[head], s)?;
                        if !index.contains_key(y.images()) {
                            index.insert(y.images().to_vec(), points.len() as u32);
                            points.push(y);
                            class_of.push(class);
                        }
                    }
                    head += 1;
                }
            }
        }
        if points.len() != size {
            return Err(Error::Verification(
                "class enumeration disagrees with class sizes".into(),
            ));
        }
        Ok(Self {
            group: g.clone(),
            kappas,
            class_invariants,
            classes,
            points,
            index,
            class_of,
            roots,
        })
    }
    pub(super) fn size(&self) -> usize {
        self.points.len()
    }
    pub(super) fn kappa_of(&self, y: u32) -> &Kappa {
        &self.classes[self.class_of[y as usize] as usize].1
    }
    pub(super) fn lookup(&self, p: &Permutation) -> Option<u32> {
        self.index.get(p.images()).copied()
    }
    fn conjugate_point(&self, y: u32, t: u32) -> Result<u32> {
        let image = conjugate(&self.points[y as usize], &self.points[t as usize])?;
        self.lookup(&image)
            .ok_or_else(|| Error::Verification("Y is not closed under conjugation".into()))
    }

    /// The enumeration of `Y` by conjugation with `tuple`, which must
    /// generate `G`.
    pub(super) fn enumeration(&self, tuple: Vec<u32>) -> Result<Enumeration> {
        let size = self.size();
        let mut parent: Vec<Option<(u32, u32)>> = vec![None; size];
        let mut seen = vec![false; size];
        let mut order = Vec::with_capacity(size);
        for &r in &self.roots {
            seen[r as usize] = true;
            order.push(r);
            let mut head = order.len() - 1;
            while head < order.len() {
                caylex_core::resources::checkpoint()?;
                let y = order[head];
                head += 1;
                for (j, &t) in tuple.iter().enumerate() {
                    let z = self.conjugate_point(y, t)?;
                    if !std::mem::replace(&mut seen[z as usize], true) {
                        parent[z as usize] = Some((y, j as u32));
                        order.push(z);
                    }
                }
            }
        }
        if order.len() != size {
            return Err(Error::Verification(
                "the tuple does not generate the group".into(),
            ));
        }
        let source = PermutationGroup::with_base(
            self.group.degree(),
            tuple
                .iter()
                .map(|&t| self.points[t as usize].clone())
                .collect(),
            self.group.base(),
        )?;
        if source.order() != self.group.order() {
            return Err(Error::Verification(
                "the tuple does not generate the group".into(),
            ));
        }
        Ok(Enumeration {
            tuple,
            parent,
            order,
            source,
        })
    }
    /// A generating tuple containing every class representative of `Y`
    /// (then the enumeration roots are in the tuple).
    pub(super) fn tuple_with_roots(&self) -> Result<Vec<u32>> {
        let n = self.group.degree();
        let order = self.group.order();
        let mut tuple = self.roots.clone();
        let span = |t: &[u32]| {
            PermutationGroup::new(
                n,
                t.iter().map(|&y| self.points[y as usize].clone()).collect(),
            )
        };
        let mut group = span(&tuple)?;
        for y in 0..self.size() as u32 {
            if group.order() == order {
                break;
            }
            if !group.contains(&self.points[y as usize])? {
                tuple.push(y);
                group = span(&tuple)?;
            }
        }
        Ok(tuple)
    }

    /// Whether `t_j ↦ images[j]` (permutations of `target`'s points)
    /// extends to a homomorphism `G → H`: `|⟨(t, φ t)⟩| = |G|`.
    pub(super) fn is_homomorphism(
        &self,
        enumeration: &Enumeration,
        target: &Frame,
        images: &[Permutation],
    ) -> Result<bool> {
        let n = self.group.degree();
        let pairs = enumeration
            .tuple
            .iter()
            .zip(images)
            .map(|(&t, image)| {
                let mut joined = self.points[t as usize].images().to_vec();
                joined.extend(image.images().iter().map(|&y| y + n as u32));
                Permutation::new(joined)
            })
            .collect::<Result<Vec<_>>>()?;
        let graph =
            PermutationGroup::with_base(n + target.group.degree(), pairs, self.group.base())?;
        Ok(graph.order() == self.group.order())
    }

    /// The map on `Y` of the homomorphism with `t_j ↦ images[j]`, as points
    /// of `target`, or `None` if some image leaves `Y_target`.
    /// Representatives that are not in the tuple are evaluated on a
    /// straight-line program; every other point by `φ(p^t) = φ(p)^{φ(t)}`.
    pub(super) fn map_on_points(
        &self,
        enumeration: &Enumeration,
        target: &Frame,
        images: &[Permutation],
    ) -> Result<Option<Vec<u32>>> {
        let size = self.size();
        let mut map = vec![u32::MAX; size];
        for (&t, image) in enumeration.tuple.iter().zip(images) {
            match target.lookup(image) {
                Some(p) => map[t as usize] = p,
                None => return Ok(None),
            }
        }
        for &y in &enumeration.order {
            caylex_core::resources::checkpoint()?;
            if map[y as usize] != u32::MAX {
                continue;
            }
            let image = match enumeration.parent[y as usize] {
                Some((p, j)) => conjugate(
                    &target.points[map[p as usize] as usize],
                    &images[j as usize],
                )?,
                None => {
                    let slp = enumeration
                        .source
                        .factorize_in_input_generators(&self.points[y as usize])?
                        .ok_or_else(|| Error::Verification("a point outside G".into()))?;
                    slp.evaluate_on(target.group.degree(), images)?
                }
            };
            match target.lookup(&image) {
                Some(p) => map[y as usize] = p,
                None => return Ok(None),
            }
        }
        Ok(Some(map))
    }

    /// Whether the bijection `pi: Y → Y_target` is the restriction of an
    /// isomorphism (conditions (1) and (2) of the module documentation),
    /// for an enumeration whose tuple contains every representative.
    pub(super) fn extends(
        &self,
        enumeration: &Enumeration,
        target: &Frame,
        pi: &[u32],
    ) -> Result<bool> {
        let size = self.size();
        if pi.len() != size || target.size() != size {
            return Ok(false);
        }
        for &y in &enumeration.order {
            if let Some((p, j)) = enumeration.parent[y as usize] {
                let t = enumeration.tuple[j as usize];
                let expected = target.conjugate_point(pi[p as usize], pi[t as usize])?;
                if pi[y as usize] != expected {
                    return Ok(false);
                }
            }
        }
        let images: Vec<Permutation> = enumeration
            .tuple
            .iter()
            .map(|&t| target.points[pi[t as usize] as usize].clone())
            .collect();
        self.is_homomorphism(enumeration, target, &images)
    }

    /// The structure on `Y`: colour `κ`, arc `y → y⁻¹`, conjugation
    /// `(x, y) ↦ y^x` (rows are bijections: 8 bytes per pair) and the product
    /// where it lies in `Y` (24 bytes per product in `Y`). Builds `|Y|²`
    /// products.
    pub(super) fn structure(&self, enumeration: &Enumeration) -> Result<TernaryStructure<'static>> {
        let size = self.size();
        // Conjugation by every point, as maps of `Y`: directly for the
        // representatives, and `c_x = a_t ∘ c_p ∘ a_t⁻¹` for `x = p^t`
        // (`a_t` is conjugation by `t`).
        let mut act: Vec<Vec<u32>> = Vec::with_capacity(enumeration.tuple.len());
        for &t in &enumeration.tuple {
            act.push(
                (0..size as u32)
                    .map(|y| self.conjugate_point(y, t))
                    .collect::<Result<_>>()?,
            );
        }
        let inverse_act: Vec<Vec<u32>> = act
            .iter()
            .map(|row| {
                let mut inverse = vec![0u32; size];
                for (y, &z) in row.iter().enumerate() {
                    inverse[z as usize] = y as u32;
                }
                inverse
            })
            .collect();
        let mut conj = vec![0u32; size * size];
        for &x in &enumeration.order {
            caylex_core::resources::checkpoint()?;
            let x = x as usize;
            match enumeration.parent[x] {
                None => {
                    for y in 0..size {
                        conj[x * size + y] = self.conjugate_point(y as u32, x as u32)?;
                    }
                }
                Some((p, j)) => {
                    let (a, a_inv) = (&act[j as usize], &inverse_act[j as usize]);
                    for y in 0..size {
                        let w = a_inv[y] as usize;
                        conj[x * size + y] = a[conj[p as usize * size + w] as usize];
                    }
                }
            }
        }
        let conjugation = BijectiveRows::new(size, 0, conj)?;
        let mut buffer = Vec::with_capacity(self.group.degree());
        let mut failure = None;
        let multiplication = Operation::from_rows(size, 1, |x, row| {
            if failure.is_some() {
                return;
            }
            if let Err(e) = caylex_core::resources::checkpoint() {
                failure = Some(e);
                return;
            }
            for y in 0..size {
                if self.points[x as usize]
                    .compose_into(&self.points[y], &mut buffer)
                    .is_ok()
                {
                    if let Some(&z) = self.index.get(buffer.as_slice()) {
                        row.push((y as u32, z));
                    }
                }
            }
        })?;
        if let Some(e) = failure {
            return Err(e);
        }
        let colors: Vec<u32> = (0..size as u32)
            .map(|y| {
                self.kappas
                    .binary_search(self.kappa_of(y))
                    .expect("a κ of Y") as u32
            })
            .collect();
        let arcs: Vec<(u32, u32, u32)> = (0..size)
            .map(|y| {
                self.lookup(&self.points[y].inverse())
                    .map(|z| (y as u32, z, 0))
                    .ok_or_else(|| Error::Verification("Y is not closed under inverses".into()))
            })
            .collect::<Result<_>>()?;
        TernaryStructure::new(
            colors,
            &arcs,
            vec![Box::new(conjugation), Box::new(multiplication)],
        )
    }

    /// `Inn(G)` restricted to `Y`: conjugation by the elements of `tuple`.
    pub(super) fn inner(&self, tuple: &[u32]) -> Result<PermutationGroup> {
        let generators = tuple
            .iter()
            .map(|&t| {
                Permutation::new(
                    (0..self.size() as u32)
                        .map(|y| self.conjugate_point(y, t))
                        .collect::<Result<_>>()?,
                )
            })
            .collect::<Result<Vec<_>>>()?;
        PermutationGroup::new(self.size(), generators)
    }
}
