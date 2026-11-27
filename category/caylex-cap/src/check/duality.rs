//! Checks of daggers and duals by definition (see [`crate::duality`]): the
//! dagger axioms, dagger monoidal and dagger braided structures, the
//! compatibility of a dagger with duals, rigidity, pivotal and spherical
//! structures, and ribbon twists.
//!
//! As for the monoidal structures, a coherence part on objects alone and a
//! full check over listed morphisms ("Coherence and axioms" in the
//! documentation of [`crate::check`], which re-exports these checks, says
//! which structures have only one of them).
use super::{goes, pairs, triples};
use crate::category::FiniteHomSets;
use crate::duality::{self, DaggerCategory, PivotalCategory, RigidMonoidalCategory};
use crate::error::{Error, Result};
use crate::monoidal::{BraidedMonoidalCategory, MonoidalCategory};

const AXIOM: fn(&'static str) -> Error = Error::AxiomFails;

/// The listed hom-sets among the given objects: `[i][j]` lists
/// `objects[i] → objects[j]`.
fn listed<C: FiniteHomSets>(
    c: &C,
    objects: &[C::Object],
    limit: usize,
) -> Result<Vec<Vec<Vec<C::Morphism>>>> {
    objects
        .iter()
        .map(|a| objects.iter().map(|b| c.morphisms(a, b, limit)).collect())
        .collect()
}

/// The dagger axioms on the given objects, over the listed morphisms among
/// them: `f†` is a well-defined morphism `b → a` for `f: a → b`, `f†† = f`,
/// `id† = id`, and `(f ; g)† = g† ; f†` for every composable pair of listed
/// morphisms.
pub fn dagger_axioms<C: FiniteHomSets + DaggerCategory>(
    c: &C,
    objects: &[C::Object],
    limit: usize,
) -> Result<()> {
    let homs = listed(c, objects, limit)?;
    let n = objects.len();
    let mut daggers = vec![vec![Vec::new(); n]; n];
    for (i, a) in objects.iter().enumerate() {
        let id = c.identity_morphism(a);
        if !c.is_equal_for_morphisms(&c.dagger(&id)?, &id) {
            return Err(AXIOM("id† ≠ id"));
        }
        for (j, b) in objects.iter().enumerate() {
            for f in &homs[i][j] {
                let d = c.dagger(f)?;
                if !goes(c, &d, b, a) {
                    return Err(AXIOM("f† is not a well-defined morphism b → a"));
                }
                if !c.is_equal_for_morphisms(&c.dagger(&d)?, f) {
                    return Err(AXIOM("f†† ≠ f"));
                }
                daggers[i][j].push(d);
            }
        }
    }
    for (i, j, k) in triples(n) {
        for (x, f) in homs[i][j].iter().enumerate() {
            for (y, g) in homs[j][k].iter().enumerate() {
                let left = c.dagger(&c.pre_compose(f, g)?)?;
                let right = c.pre_compose(&daggers[j][k][y], &daggers[i][j][x])?;
                if !c.is_equal_for_morphisms(&left, &right) {
                    return Err(AXIOM("(f ; g)† ≠ g† ; f†"));
                }
            }
        }
    }
    Ok(())
}

/// The coherence part of a dagger monoidal structure: on the given objects,
/// the unitors and associators are unitary (`λ† = λ⁻¹`, `ρ† = ρ⁻¹`, `α† =
/// α⁻¹`, comparing the dagger with the inverse that the monoidal structure
/// gives; [`super::monoidal_coherence`] checks that it is the inverse).
pub fn dagger_monoidal_coherence<C: DaggerCategory + MonoidalCategory>(
    c: &C,
    objects: &[C::Object],
) -> Result<()> {
    let eq = |f: &C::Morphism, g: &C::Morphism| c.is_equal_for_morphisms(f, g);
    for a in objects {
        if !eq(&c.dagger(&c.left_unitor(a)?)?, &c.left_unitor_inverse(a)?) {
            return Err(AXIOM("the left unitor is not unitary: λ† ≠ λ⁻¹"));
        }
        if !eq(&c.dagger(&c.right_unitor(a)?)?, &c.right_unitor_inverse(a)?) {
            return Err(AXIOM("the right unitor is not unitary: ρ† ≠ ρ⁻¹"));
        }
        for b in objects {
            for x in objects {
                let alpha = c.associator_left_to_right(a, b, x)?;
                if !eq(&c.dagger(&alpha)?, &c.associator_right_to_left(a, b, x)?) {
                    return Err(AXIOM("the associator is not unitary: α† ≠ α⁻¹"));
                }
            }
        }
    }
    Ok(())
}

/// The dagger monoidal axioms: [`dagger_monoidal_coherence`], and `(f ⊗
/// g)† = f† ⊗ g†` for every pair of listed morphisms among the objects.
pub fn dagger_monoidal_axioms<C: FiniteHomSets + DaggerCategory + MonoidalCategory>(
    c: &C,
    objects: &[C::Object],
    limit: usize,
) -> Result<()> {
    dagger_monoidal_coherence(c, objects)?;
    let homs: Vec<C::Morphism> = listed(c, objects, limit)?
        .into_iter()
        .flatten()
        .flatten()
        .collect();
    let daggers = homs
        .iter()
        .map(|f| c.dagger(f))
        .collect::<Result<Vec<_>>>()?;
    for (f, df) in homs.iter().zip(&daggers) {
        for (g, dg) in homs.iter().zip(&daggers) {
            let left = c.dagger(&c.tensor_product_on_morphisms(f, g)?)?;
            if !c.is_equal_for_morphisms(&left, &c.tensor_product_on_morphisms(df, dg)?) {
                return Err(AXIOM("(f ⊗ g)† ≠ f† ⊗ g†"));
            }
        }
    }
    Ok(())
}

/// The braiding is unitary on the given objects: `σ_{a,b}† = σ_{a,b}⁻¹`.
pub fn dagger_braided_coherence<C: DaggerCategory + BraidedMonoidalCategory>(
    c: &C,
    objects: &[C::Object],
) -> Result<()> {
    for a in objects {
        for b in objects {
            let sigma = c.braiding(a, b)?;
            if !c.is_equal_for_morphisms(&c.dagger(&sigma)?, &c.braiding_inverse(a, b)?) {
                return Err(AXIOM("the braiding is not unitary: σ† ≠ σ⁻¹"));
            }
        }
    }
    Ok(())
}

/// The compatibility of a dagger with a pivotal structure on the given
/// objects (a dagger pivotal category; with the pivotal structure of a
/// symmetry, a dagger compact category in the sense of Abramsky and
/// Coecke): the right duality data are the daggers of the left ones,
/// `ev'_a = coev_a†` and `coev'_a = ev_a†`.
pub fn dagger_duality_coherence<C: DaggerCategory + PivotalCategory>(
    c: &C,
    objects: &[C::Object],
) -> Result<()> {
    for a in objects {
        let (ev, coev) = (c.evaluation_for_dual(a)?, c.coevaluation_for_dual(a)?);
        if !c.is_equal_for_morphisms(&c.right_evaluation_for_dual(a)?, &c.dagger(&coev)?) {
            return Err(AXIOM("ev'_a ≠ coev_a†"));
        }
        if !c.is_equal_for_morphisms(&c.right_coevaluation_for_dual(a)?, &c.dagger(&ev)?) {
            return Err(AXIOM("coev'_a ≠ ev_a†"));
        }
    }
    Ok(())
}

/// The two snakes of left duality data `(d, ev: d ⊗ a → 1, coev: 1 → a ⊗
/// d)` of `a`, after checking the ends.
fn left_snakes<C: MonoidalCategory>(
    c: &C,
    a: &C::Object,
    d: &C::Object,
    ev: &C::Morphism,
    coev: &C::Morphism,
    what: [&'static str; 3],
) -> Result<()> {
    let unit = c.tensor_unit()?;
    if !goes(c, ev, &c.tensor_product_on_objects(d, a)?, &unit)
        || !goes(c, coev, &unit, &c.tensor_product_on_objects(a, d)?)
    {
        return Err(AXIOM(what[0]));
    }
    let (id_a, id_d) = (c.identity_morphism(a), c.identity_morphism(d));
    let first = c.pre_compose_list(&[
        c.left_unitor_inverse(a)?,
        c.tensor_product_on_morphisms(coev, &id_a)?,
        c.associator_left_to_right(a, d, a)?,
        c.tensor_product_on_morphisms(&id_a, ev)?,
        c.right_unitor(a)?,
    ])?;
    if !c.is_equal_for_morphisms(&first, &id_a) {
        return Err(AXIOM(what[1]));
    }
    let second = c.pre_compose_list(&[
        c.right_unitor_inverse(d)?,
        c.tensor_product_on_morphisms(&id_d, coev)?,
        c.associator_right_to_left(d, a, d)?,
        c.tensor_product_on_morphisms(ev, &id_d)?,
        c.left_unitor(d)?,
    ])?;
    if !c.is_equal_for_morphisms(&second, &id_d) {
        return Err(AXIOM(what[2]));
    }
    Ok(())
}

/// The snakes of the left duality data of `a`.
fn rigid_snakes<C: RigidMonoidalCategory>(c: &C, a: &C::Object) -> Result<()> {
    let d = c.dual_on_objects(a)?;
    if !c.is_well_defined_object(&d) {
        return Err(AXIOM("a* is not a well-defined object"));
    }
    left_snakes(
        c,
        a,
        &d,
        &c.evaluation_for_dual(a)?,
        &c.coevaluation_for_dual(a)?,
        [
            "ev_a or coev_a is not a well-defined morphism a* ⊗ a → 1 or 1 → a ⊗ a*",
            "first snake: (coev ⊗ id) ; α ; (id ⊗ ev) ≠ id_a",
            "second snake: (id ⊗ coev) ; α⁻¹ ; (ev ⊗ id) ≠ id_{a*}",
        ],
    )
}

/// The right duality data of `a` are left duality data of `a*` with dual
/// `a` (`ev'_a: a ⊗ a* → 1`, `coev'_a: 1 → a* ⊗ a`), so their snakes are
/// [`left_snakes`] for `a*`.
fn pivotal_snakes<C: PivotalCategory>(c: &C, a: &C::Object) -> Result<()> {
    let d = c.dual_on_objects(a)?;
    left_snakes(
        c,
        &d,
        a,
        &c.right_evaluation_for_dual(a)?,
        &c.right_coevaluation_for_dual(a)?,
        [
            "ev'_a or coev'_a is not a well-defined morphism a ⊗ a* → 1 or 1 → a* ⊗ a",
            "first right snake: (coev' ⊗ id) ; α ; (id ⊗ ev') ≠ id_{a*}",
            "second right snake: (id ⊗ coev') ; α⁻¹ ; (ev' ⊗ id) ≠ id_a",
        ],
    )
}

/// Rigidity on the given objects: each `a*` is a well-defined object, and
/// `ev_a`, `coev_a` are well-defined morphisms `a* ⊗ a → 1`, `1 → a ⊗ a*`
/// satisfying both snake identities.
pub fn rigid_coherence<C: RigidMonoidalCategory>(c: &C, objects: &[C::Object]) -> Result<()> {
    objects.iter().try_for_each(|a| rigid_snakes(c, a))
}

/// [`rigid_coherence`], and for every listed `f: a → b` among the objects,
/// `dual_on_morphisms(f)` is a well-defined morphism `b* → a*` equal to the
/// left mate [`duality::left_dual_on_morphisms`] (which a category may
/// compute otherwise); the mate is a contravariant functor by the snake
/// identities.
pub fn rigid_axioms<C: FiniteHomSets + RigidMonoidalCategory>(
    c: &C,
    objects: &[C::Object],
    limit: usize,
) -> Result<()> {
    rigid_coherence(c, objects)?;
    for a in objects {
        let da = c.dual_on_objects(a)?;
        for b in objects {
            let db = c.dual_on_objects(b)?;
            for f in c.morphisms(a, b, limit)? {
                let dual = c.dual_on_morphisms(&f)?;
                if !goes(c, &dual, &db, &da) {
                    return Err(AXIOM("f* is not a well-defined morphism b* → a*"));
                }
                if !c.is_equal_for_morphisms(&dual, &duality::left_dual_on_morphisms(c, &f)?) {
                    return Err(AXIOM("dual_on_morphisms(f) is not the left mate of f"));
                }
            }
        }
    }
    Ok(())
}

/// The coherence part of a pivotal structure on the given objects (see the
/// module documentation of [`crate::duality`]): rigidity on the objects
/// and on their tensor products `a ⊗ b`; the right duality data of each
/// object and of each `a ⊗ b` are well-defined morphisms satisfying the
/// right snakes; and the pivotal structure is monoidal, `φ^L_{a,b} =
/// φ^R_{a,b}` ([`duality::dual_of_tensor_product`] and
/// [`duality::right_dual_of_tensor_product`]) for every pair, where both
/// are also checked to intertwine the evaluations they compare: `(φ^L ⊗
/// id) ; ev^{comp} = ev_{a⊗b}` and `(id ⊗ φ^R) ; ev'^{comp} = ev'_{a⊗b}`.
/// With naturality ([`pivotal_axioms`]) this is the definition, on objects
/// whose chosen duals (also those of `a*`, `b*` and `(a ⊗ b)*`, through
/// which `δ` and the monoidal structure of `(−)**` are defined) satisfy
/// the snakes; for those not among the objects, give them to
/// [`rigid_coherence`] too.
pub fn pivotal_coherence<C: PivotalCategory>(c: &C, objects: &[C::Object]) -> Result<()> {
    for a in objects {
        rigid_snakes(c, a)?;
        pivotal_snakes(c, a)?;
    }
    for (i, j) in pairs(objects.len()) {
        let (a, b) = (&objects[i], &objects[j]);
        let ab = c.tensor_product_on_objects(a, b)?;
        rigid_snakes(c, &ab)?;
        pivotal_snakes(c, &ab)?;
        let left = duality::dual_of_tensor_product(c, a, b)?;
        let right = duality::right_dual_of_tensor_product(c, a, b)?;
        let ev = duality::composite_evaluation(c, a, b)?;
        let ev_right = duality::composite_right_evaluation(c, a, b)?;
        let id_ab = c.identity_morphism(&ab);
        let lhs = c.pre_compose(&c.tensor_product_on_morphisms(&left, &id_ab)?, &ev)?;
        if !c.is_equal_for_morphisms(&lhs, &c.evaluation_for_dual(&ab)?) {
            return Err(AXIOM("(φ^L ⊗ id) ; ev^{comp} ≠ ev_{a⊗b}"));
        }
        let rhs = c.pre_compose(&c.tensor_product_on_morphisms(&id_ab, &right)?, &ev_right)?;
        if !c.is_equal_for_morphisms(&rhs, &c.right_evaluation_for_dual(&ab)?) {
            return Err(AXIOM("(id ⊗ φ^R) ; ev'^{comp} ≠ ev'_{a⊗b}"));
        }
        if !c.is_equal_for_morphisms(&left, &right) {
            return Err(AXIOM(
                "the pivotal structure is not monoidal: φ^L_{a,b} ≠ φ^R_{a,b}",
            ));
        }
    }
    Ok(())
}

/// [`pivotal_coherence`] and naturality: for every listed `f: a → b`
/// among the objects, the left and right mates agree, `f^∨ = f^{∨'}`
/// ([`duality::left_dual_on_morphisms`],
/// [`duality::right_dual_on_morphisms`]); `δ` is then natural (see the
/// module documentation of [`crate::duality`]).
pub fn pivotal_axioms<C: FiniteHomSets + PivotalCategory>(
    c: &C,
    objects: &[C::Object],
    limit: usize,
) -> Result<()> {
    pivotal_coherence(c, objects)?;
    for a in objects {
        for b in objects {
            for f in c.morphisms(a, b, limit)? {
                let left = duality::left_dual_on_morphisms(c, &f)?;
                if !c.is_equal_for_morphisms(&left, &duality::right_dual_on_morphisms(c, &f)?) {
                    return Err(AXIOM(
                        "the pivotal structure is not natural: left and right mates differ",
                    ));
                }
            }
        }
    }
    Ok(())
}

/// The dimensions of the given objects agree, `tr_L(id_a) = tr_R(id_a)`.
/// In a semisimple linear category with `End(a) = k` for every simple `a`
/// (a fusion category), this for every simple object is equivalent to
/// sphericality: an endomorphism `f` of `X ≅ ⊕_a x_a a` is a matrix `f_a`
/// of scalars on the copies of each `a` (not, in general, a combination of
/// the identities of the summands: a nilpotent `f` of `a ⊕ a` is not), and
/// as both traces are linear and cyclic, `tr(f) = Σ_a tr(f_a) d_a` for
/// either trace and its dimensions. In general, [`spherical_axioms`] checks
/// every listed endomorphism.
pub fn spherical_coherence<C: PivotalCategory>(c: &C, objects: &[C::Object]) -> Result<()> {
    for a in objects {
        if !c.is_equal_for_morphisms(
            &duality::left_dimension(c, a)?,
            &duality::right_dimension(c, a)?,
        ) {
            return Err(AXIOM("the left and right dimensions differ"));
        }
    }
    Ok(())
}

/// Sphericality on the given objects: [`spherical_coherence`], and `tr_L(f)
/// = tr_R(f)` for every listed endomorphism `f` of each object.
pub fn spherical_axioms<C: FiniteHomSets + PivotalCategory>(
    c: &C,
    objects: &[C::Object],
    limit: usize,
) -> Result<()> {
    spherical_coherence(c, objects)?;
    for a in objects {
        for f in c.morphisms(a, a, limit)? {
            if !c
                .is_equal_for_morphisms(&duality::left_trace(c, &f)?, &duality::right_trace(c, &f)?)
            {
                return Err(AXIOM("the left and right traces of an endomorphism differ"));
            }
        }
    }
    Ok(())
}

/// The coherence part of a ribbon structure for the twist
/// [`duality::twist`] on the given objects: `θ_1 = id`; `θ_a` is a
/// well-defined morphism `a → a`; it is balanced, `θ_{a⊗b} = σ_{a,b} ;
/// σ_{b,a} ; (θ_a ⊗ θ_b)`; and it is compatible with duals, `θ_{a*} =
/// (θ_a)*`.
pub fn ribbon_coherence<C: BraidedMonoidalCategory + PivotalCategory>(
    c: &C,
    objects: &[C::Object],
) -> Result<()> {
    ribbon_twists(c, objects).map(|_| ())
}

/// [`ribbon_coherence`], giving back the twists of the objects for the
/// naturality part.
fn ribbon_twists<C: BraidedMonoidalCategory + PivotalCategory>(
    c: &C,
    objects: &[C::Object],
) -> Result<Vec<C::Morphism>> {
    let unit = c.tensor_unit()?;
    if !c.is_equal_for_morphisms(&duality::twist(c, &unit)?, &c.identity_morphism(&unit)) {
        return Err(AXIOM("θ_1 ≠ id"));
    }
    let mut thetas = Vec::with_capacity(objects.len());
    for a in objects {
        let theta = duality::twist(c, a)?;
        if !goes(c, &theta, a, a) {
            return Err(AXIOM("θ_a is not a well-defined morphism a → a"));
        }
        let da = c.dual_on_objects(a)?;
        if !c.is_equal_for_morphisms(&duality::twist(c, &da)?, &c.dual_on_morphisms(&theta)?) {
            return Err(AXIOM("θ_{a*} ≠ (θ_a)*"));
        }
        thetas.push(theta);
    }
    for (i, j) in pairs(objects.len()) {
        let (a, b) = (&objects[i], &objects[j]);
        let ab = c.tensor_product_on_objects(a, b)?;
        let balanced = c.pre_compose(
            &duality::double_braiding(c, a, b)?,
            &c.tensor_product_on_morphisms(&thetas[i], &thetas[j])?,
        )?;
        if !c.is_equal_for_morphisms(&duality::twist(c, &ab)?, &balanced) {
            return Err(AXIOM("θ is not balanced: θ_{a⊗b} ≠ σ ; σ ; (θ_a ⊗ θ_b)"));
        }
    }
    Ok(thetas)
}

/// [`ribbon_coherence`], and the naturality of `θ`: `f ; θ_b = θ_a ; f`
/// for every listed `f: a → b` among the objects; and `θ_a` is
/// invertible, its inverse being among the listed endomorphisms of `a`.
pub fn ribbon_axioms<C: FiniteHomSets + BraidedMonoidalCategory + PivotalCategory>(
    c: &C,
    objects: &[C::Object],
    limit: usize,
) -> Result<()> {
    let thetas = ribbon_twists(c, objects)?;
    for (i, a) in objects.iter().enumerate() {
        let id = c.identity_morphism(a);
        let mut invertible = false;
        for g in c.morphisms(a, a, limit)? {
            if c.is_equal_for_morphisms(&c.pre_compose(&thetas[i], &g)?, &id)
                && c.is_equal_for_morphisms(&c.pre_compose(&g, &thetas[i])?, &id)
            {
                invertible = true;
                break;
            }
        }
        if !invertible {
            return Err(AXIOM("θ_a is not invertible"));
        }
        for (j, b) in objects.iter().enumerate() {
            for f in c.morphisms(a, b, limit)? {
                if !c.is_equal_for_morphisms(
                    &c.pre_compose(&f, &thetas[j])?,
                    &c.pre_compose(&thetas[i], &f)?,
                ) {
                    return Err(AXIOM("θ is not natural"));
                }
            }
        }
    }
    Ok(())
}
