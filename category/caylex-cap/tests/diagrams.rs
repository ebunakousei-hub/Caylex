//! Limits and colimits of finite diagrams: their universal properties by
//! definition on random diagrams of finite sets and matrices (with cycles,
//! loops, parallel edges and isolated vertices), the special shapes
//! (products, equalizers, fiber products) against their own
//! constructions, limits of `C`-sets against the representables and their
//! colimits pointwise, and the errors.
use caylex_cap::{
    CSet, Category, Copresheaves, Diagram, Error, FinMap, FinSets, HasDirectProducts,
    HasEqualizers, HasFiberProducts, HasFiniteColimits, HasFiniteLimits, IsomorphismTests, Matrix,
    MatrixCategory, check,
};
use caylex_fincat::{Copresheaf, ValidatedFinCat};
use std::sync::Arc;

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
    fn map(&mut self, source: usize, range: usize) -> FinMap {
        FinMap::new(
            source,
            range,
            (0..source).map(|_| self.below(range)).collect(),
        )
        .unwrap()
    }
    fn matrix(&mut self, c: &MatrixCategory, rows: usize, cols: usize) -> Matrix {
        let p = c.field().characteristic() as usize;
        c.matrix(
            rows,
            cols,
            (0..rows * cols).map(|_| self.below(p)).collect(),
        )
        .unwrap()
    }
    /// A random graph on `vertices` with `edges` edges (loops and parallel
    /// edges allowed).
    fn graph(&mut self, vertices: usize, edges: usize) -> Vec<(usize, usize)> {
        (0..edges)
            .map(|_| (self.below(vertices) as usize, self.below(vertices) as usize))
            .collect()
    }
}

#[test]
fn random_diagrams_of_finite_sets() {
    let mut rng = Rng(1);
    for round in 0..60 {
        let vertices = 1 + rng.below(3) as usize;
        let sizes: Vec<usize> = (0..vertices).map(|_| 1 + rng.below(3) as usize).collect();
        let count = rng.below(4) as usize;
        let edges = rng.graph(vertices, count);
        let morphisms = edges
            .iter()
            .map(|&(s, t)| {
                // Some edges are identities or constant, so that limits are
                // not always empty.
                let f = if round % 3 == 0 && sizes[s] == sizes[t] {
                    FinSets.identity_morphism(&sizes[s])
                } else {
                    rng.map(sizes[s], sizes[t])
                };
                (s, f, t)
            })
            .collect();
        let diagram = Diagram::new(&FinSets, sizes, morphisms).unwrap();
        check::limit_of_diagram(&FinSets, &diagram, &[0, 1, 2], LIMIT).unwrap();
        check::colimit_of_diagram(&FinSets, &diagram, &[0, 1, 2], LIMIT).unwrap();
    }
}

#[test]
fn random_diagrams_of_matrices() {
    let m = MatrixCategory::new(2).unwrap();
    let mut rng = Rng(2);
    for _ in 0..40 {
        let vertices = 1 + rng.below(3) as usize;
        let dims: Vec<usize> = (0..vertices).map(|_| rng.below(3) as usize).collect();
        let count = rng.below(3) as usize;
        let edges = rng.graph(vertices, count);
        let morphisms = edges
            .iter()
            .map(|&(s, t)| (s, rng.matrix(&m, dims[s], dims[t]), t))
            .collect();
        let diagram = Diagram::new(&m, dims, morphisms).unwrap();
        check::limit_of_diagram(&m, &diagram, &[0, 1], LIMIT).unwrap();
        check::colimit_of_diagram(&m, &diagram, &[0, 1], LIMIT).unwrap();
    }
}

/// A discrete diagram's limit is the product itself; two parallel edges
/// give the equalizer's object (with the target as a second leg); a cospan
/// gives the fiber product's.
#[test]
fn special_shapes() {
    let mut rng = Rng(3);
    for _ in 0..30 {
        let (a, b, c) = (
            1 + rng.below(4) as usize,
            1 + rng.below(3) as usize,
            1 + rng.below(4) as usize,
        );
        let discrete = Diagram::new(&FinSets, vec![a, b, c], Vec::new()).unwrap();
        assert_eq!(
            FinSets.limit(&discrete).unwrap(),
            FinSets.direct_product(&[a, b, c]).unwrap()
        );
        let (f, g) = (rng.map(a, b), rng.map(a, b));
        let pair = Diagram::new(
            &FinSets,
            vec![a, b],
            vec![(0, f.clone(), 1), (0, g.clone(), 1)],
        )
        .unwrap();
        let limit = FinSets.limit(&pair).unwrap();
        let equalizer = FinSets.equalizer(&[f.clone(), g]).unwrap();
        assert_eq!(limit.vertex, equalizer.vertex);
        assert_eq!(limit.legs[0], equalizer.legs[0]);
        assert_eq!(
            limit.legs[1],
            FinSets.pre_compose(&limit.legs[0], &f).unwrap()
        );
        let h = rng.map(c, b);
        let cospan = Diagram::new(
            &FinSets,
            vec![a, c, b],
            vec![(0, f.clone(), 2), (1, h.clone(), 2)],
        )
        .unwrap();
        let limit = FinSets.limit(&cospan).unwrap();
        let pullback = FinSets.fiber_product(&[f, h]).unwrap();
        assert_eq!(limit.vertex, pullback.vertex);
        assert_eq!(&limit.legs[..2], &pullback.legs[..]);
    }
    // The empty diagram: the terminal and the initial object.
    let empty = Diagram::new(&FinSets, Vec::new(), Vec::new()).unwrap();
    assert_eq!(FinSets.limit(&empty).unwrap().vertex, 1);
    assert_eq!(FinSets.colimit(&empty).unwrap().vertex, 0);
}

fn graphs() -> Arc<ValidatedFinCat> {
    Arc::new(
        ValidatedFinCat::from_fn(
            2,
            vec![0, 1, 0, 0],
            vec![0, 1, 1, 1],
            vec![0, 1],
            |f, g| match (f, g) {
                (0, g) => Some(g),
                (f, 1) => Some(f),
                _ => None,
            },
        )
        .unwrap(),
    )
}

fn graph(category: &Arc<ValidatedFinCat>, v: usize, s: Vec<u32>, t: Vec<u32>) -> CSet {
    let e = s.len();
    let maps = vec![(0..e as u32).collect(), (0..v as u32).collect(), s, t];
    Arc::new(Copresheaf::new(Arc::clone(category), vec![e, v], maps).unwrap())
}

/// Limits of graphs against the representables (which detect isomorphisms,
/// by Yoneda); colimits pointwise: at each object, the comparison from the
/// colimit of finite sets to the evaluated cocone is a bijection.
#[test]
fn diagrams_of_graphs() {
    let g = graphs();
    let csets = Copresheaves::new(Arc::clone(&g));
    let edge = graph(&g, 2, vec![0], vec![1]);
    let double = graph(&g, 2, vec![0, 0], vec![1, 1]);
    let path = graph(&g, 3, vec![0, 1], vec![1, 2]);
    let maps =
        |a: &CSet, b: &CSet| caylex_cap::FiniteHomSets::morphisms(&csets, a, b, LIMIT).unwrap();
    let to_double = maps(&edge, &double);
    let from_edge = maps(&edge, &path);
    let diagrams = [
        // Two parallel maps and a third object hanging off the target.
        Diagram::new(
            &csets,
            vec![edge.clone(), double.clone()],
            vec![(0, to_double[0].clone(), 1), (0, to_double[1].clone(), 1)],
        )
        .unwrap(),
        // A cospan and a span at once.
        Diagram::new(
            &csets,
            vec![edge.clone(), path.clone(), edge.clone()],
            vec![(0, from_edge[0].clone(), 1), (2, from_edge[1].clone(), 1)],
        )
        .unwrap(),
    ];
    let representables: Vec<CSet> = (0..2)
        .map(|a| Arc::new(Copresheaf::representable(Arc::clone(&g), a)))
        .collect();
    for diagram in &diagrams {
        check::limit_of_diagram(&csets, diagram, &representables, LIMIT).unwrap();
        let colimit = csets.colimit(diagram).unwrap();
        assert!(diagram.is_cocone(&csets, &colimit.legs));
        for c in 0..2 {
            let sizes: Vec<usize> = diagram.objects().iter().map(|x| x.size(c)).collect();
            let morphisms = diagram
                .morphisms()
                .iter()
                .map(|(s, f, t)| (*s, f.component(c), *t))
                .collect();
            let evaluated = Diagram::new(&FinSets, sizes, morphisms).unwrap();
            let sets = FinSets.colimit(&evaluated).unwrap();
            let legs: Vec<FinMap> = colimit.legs.iter().map(|l| l.component(c)).collect();
            let comparison = FinSets
                .universal_morphism_from_colimit(&evaluated, &sets, &colimit.vertex.size(c), &legs)
                .unwrap();
            assert!(FinSets.is_isomorphism(&comparison).unwrap());
        }
    }
}

#[test]
fn errors() {
    let f = FinSets.identity_morphism(&2);
    assert!(matches!(
        Diagram::new(&FinSets, vec![2], vec![(0, f.clone(), 1)]),
        Err(Error::OutOfRange { index: 1, .. })
    ));
    assert_eq!(
        Diagram::new(&FinSets, vec![2, 3], vec![(0, f.clone(), 1)]),
        Err(Error::NotADiagram)
    );
    let swap = FinMap::new(2, 2, vec![1, 0]).unwrap();
    let diagram = Diagram::new(&FinSets, vec![2, 2], vec![(0, swap, 1)]).unwrap();
    let limit = FinSets.limit(&diagram).unwrap();
    // `(id, id)` is not a cone over the swap.
    assert_eq!(
        FinSets.universal_morphism_into_limit(&diagram, &limit, &2, &[f.clone(), f]),
        Err(Error::NotACone)
    );
}
