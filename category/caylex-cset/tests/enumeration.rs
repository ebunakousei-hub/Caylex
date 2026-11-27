//! Phase 1 acceptance (category/docs/architecture.md §5): over small
//! schemas, all C-sets of small sizes are enumerated, and
//!
//! - the number of distinct canonical forms equals the number of
//!   isomorphism classes, from OEIS or from an independent brute force
//!   (lexicographically least relabelling over all permutations of every
//!   object), and
//! - `|Aut(X)|` equals the brute-force count of automorphisms.
use caylex_cset::{
    AttrType, AttrValue, Budget, CSetData, ElementMap, MorId, ObjId, Path, Schema, ValidatedCSet,
};
use std::collections::HashSet;
use std::sync::Arc;

/// All permutations of `0..n`.
fn permutations(n: usize) -> Vec<Vec<u32>> {
    let mut all = vec![vec![]];
    for _ in 0..n {
        all = all
            .into_iter()
            .flat_map(|prefix: Vec<u32>| {
                (0..n as u32)
                    .filter(|x| !prefix.contains(x))
                    .map(|x| {
                        let mut p = prefix.clone();
                        p.push(x);
                        p
                    })
                    .collect::<Vec<_>>()
            })
            .collect();
    }
    all
}

/// Every function `0..len -> 0..range`.
fn functions(len: usize, range: usize) -> Vec<Vec<u32>> {
    let mut all = vec![vec![]];
    for _ in 0..len {
        all = all
            .into_iter()
            .flat_map(|prefix: Vec<u32>| {
                (0..range as u32).map(move |y| {
                    let mut p = prefix.clone();
                    p.push(y);
                    p
                })
            })
            .collect();
    }
    all
}

/// The maps and attribute columns of a C-set, as a comparable key.
type Relabelled = (Vec<Vec<u32>>, Vec<Vec<AttrValue>>);

/// The data of `x` relabelled by one permutation per object (element `i` of
/// `c` becomes `sigma[c][i]`), as a comparable key.
fn relabelled(schema: &Schema, x: &CSetData, sigma: &[Vec<u32>]) -> Relabelled {
    let maps = schema
        .morphisms()
        .map(|f| {
            let (dom, cod) = (&sigma[schema.dom(f).index()], &sigma[schema.cod(f).index()]);
            let mut out = vec![0; dom.len()];
            for (i, &y) in x.maps[f.index()].iter().enumerate() {
                out[dom[i] as usize] = cod[y as usize];
            }
            out
        })
        .collect();
    let attributes = schema
        .attributes()
        .map(|a| {
            let s = &sigma[schema.attribute_object(a).index()];
            let mut out = x.attributes[a.index()].clone();
            for (i, v) in x.attributes[a.index()].iter().enumerate() {
                out[s[i] as usize] = v.clone();
            }
            out
        })
        .collect();
    (maps, attributes)
}

/// Every tuple of permutations, one per object.
fn relabellings(sizes: &[usize]) -> Vec<Vec<Vec<u32>>> {
    let mut all = vec![vec![]];
    for &n in sizes {
        let perms = permutations(n);
        all = all
            .into_iter()
            .flat_map(|prefix: Vec<Vec<u32>>| {
                perms.iter().map(move |p| {
                    let mut t = prefix.clone();
                    t.push(p.clone());
                    t
                })
            })
            .collect();
    }
    all
}

/// Brute force: the least relabelling (a complete invariant by definition)
/// and the number of automorphisms.
fn brute_force(schema: &Schema, x: &CSetData) -> (Relabelled, u128) {
    let mut least = None;
    let mut automorphisms = 0;
    let identity = (x.maps.clone(), x.attributes.clone());
    for sigma in relabellings(&x.sizes) {
        let key = relabelled(schema, x, &sigma);
        if key == identity {
            automorphisms += 1;
        }
        if least.as_ref().is_none_or(|l| key < *l) {
            least = Some(key);
        }
    }
    (least.unwrap(), automorphisms)
}

/// Checks a family of C-sets: canonical forms versus brute force, and the
/// automorphism group orders. Returns the number of classes.
fn check_family(schema: &Arc<Schema>, family: impl IntoIterator<Item = CSetData>) -> usize {
    let budget = Budget::default();
    let (mut forms, mut least) = (HashSet::new(), HashSet::new());
    for data in family {
        let (key, automorphisms) = brute_force(schema, &data);
        let x = ValidatedCSet::new(Arc::clone(schema), data).unwrap();
        let analysis = x.analyze(&budget).unwrap();
        assert_eq!(
            analysis.automorphisms.order().to_u128(),
            Some(automorphisms)
        );
        for g in x.automorphism_generators(&analysis.automorphisms) {
            assert!(g.is_isomorphism(&x, &x));
        }
        forms.insert(analysis.canonical_form);
        least.insert(key);
    }
    assert_eq!(forms.len(), least.len());
    forms.len()
}

fn endomorphisms() -> (Arc<Schema>, ObjId, MorId) {
    let mut b = Schema::builder();
    let x = b.object("X");
    let f = b.morphism("f", x, x);
    (Arc::new(b.build().unwrap()), x, f)
}

/// Sets with an endomorphism (functional digraphs): OEIS A001372.
#[test]
fn functional_digraphs_match_a001372() {
    let (schema, _, _) = endomorphisms();
    let known = [1, 3, 7, 19, 47, 130];
    let largest = if cfg!(debug_assertions) { 5 } else { 6 };
    for n in 1..=largest {
        let mut forms = HashSet::new();
        for map in functions(n, n) {
            let data = CSetData {
                sizes: vec![n],
                maps: vec![map],
                attributes: vec![],
            };
            let x = ValidatedCSet::new(Arc::clone(&schema), data).unwrap();
            forms.insert(x.analyze(&Budget::default()).unwrap().canonical_form);
        }
        assert_eq!(forms.len(), known[n - 1], "n = {n}");
    }
    // And against the brute force, with automorphism group orders.
    for n in 1..=4 {
        let family = functions(n, n).into_iter().map(|map| CSetData {
            sizes: vec![n],
            maps: vec![map],
            attributes: vec![],
        });
        assert_eq!(check_family(&schema, family), known[n - 1]);
    }
}

fn graphs() -> Arc<Schema> {
    let mut b = Schema::builder();
    let (v, e) = (b.object("V"), b.object("E"));
    b.morphism("src", e, v);
    b.morphism("tgt", e, v);
    Arc::new(b.build().unwrap())
}

/// Directed multigraphs with loops (the schema of graphs) on up to 3
/// vertices and 3 edges.
#[test]
fn graphs_match_the_brute_force() {
    let schema = graphs();
    let mut classes = vec![];
    for v in 0..=3 {
        for e in 0..=3 {
            if cfg!(debug_assertions) && v * e > 6 {
                continue;
            }
            let family = functions(e, v).into_iter().flat_map(|src| {
                functions(e, v).into_iter().map(move |tgt| CSetData {
                    sizes: vec![v, e],
                    maps: vec![src.clone(), tgt],
                    attributes: vec![],
                })
            });
            classes.push(((v, e), check_family(&schema, family)));
        }
    }
    // Spot values counted by hand: one vertex and e edges (all loops) is
    // one class; two vertices and one edge is a loop or an edge (2 classes).
    assert!(classes.contains(&((1, 3), 1)));
    assert!(classes.contains(&((2, 1), 2)));
}

/// Reflexive graphs: `refl ; src = refl ; tgt = id`. The equations are
/// checked by `ValidatedCSet::new`; the test counts the accepted data
/// against an independent check of the equations.
#[test]
fn reflexive_graphs_match_the_brute_force() {
    let mut b = Schema::builder();
    let (v, e) = (b.object("V"), b.object("E"));
    let (src, tgt) = (b.morphism("src", e, v), b.morphism("tgt", e, v));
    let refl = b.morphism("refl", v, e);
    b.equation(Path::new(v, [refl, src]), Path::identity(v));
    b.equation(Path::new(v, [refl, tgt]), Path::identity(v));
    let schema = Arc::new(b.build().unwrap());
    for vertices in 0..=2 {
        for edges in vertices..=vertices + 2 {
            let mut family = vec![];
            for s in functions(edges, vertices) {
                for t in functions(edges, vertices) {
                    for r in functions(vertices, edges) {
                        let lawful = (0..vertices)
                            .all(|x| s[r[x] as usize] == x as u32 && t[r[x] as usize] == x as u32);
                        let data = CSetData {
                            sizes: vec![vertices, edges],
                            maps: vec![s.clone(), t.clone(), r],
                            attributes: vec![],
                        };
                        let accepted =
                            ValidatedCSet::new(Arc::clone(&schema), data.clone()).is_ok();
                        assert_eq!(accepted, lawful);
                        if lawful {
                            family.push(data);
                        }
                    }
                }
            }
            check_family(&schema, family);
        }
    }
}

/// Graphs with an integer weight on vertices and a text label on edges.
#[test]
fn attributed_graphs_match_the_brute_force() {
    let mut b = Schema::builder();
    let (v, e) = (b.object("V"), b.object("E"));
    b.morphism("src", e, v);
    b.morphism("tgt", e, v);
    b.attribute("weight", v, AttrType::Int);
    b.attribute("label", e, AttrType::Text);
    let schema = Arc::new(b.build().unwrap());
    let weights = [AttrValue::Int(-1), AttrValue::Int(7)];
    let labels = [AttrValue::Text("a".into()), AttrValue::Text("b".into())];
    for (vertices, edges) in [(1, 1), (2, 1), (2, 2), (3, 1)] {
        let mut family = vec![];
        for s in functions(edges, vertices) {
            for t in functions(edges, vertices) {
                for w in functions(vertices, 2) {
                    for l in functions(edges, 2) {
                        family.push(CSetData {
                            sizes: vec![vertices, edges],
                            maps: vec![s.clone(), t.clone()],
                            attributes: vec![
                                w.iter().map(|&i| weights[i as usize].clone()).collect(),
                                l.iter().map(|&i| labels[i as usize].clone()).collect(),
                            ],
                        });
                    }
                }
            }
        }
        check_family(&schema, family);
    }
}

/// Attribute values, not their ranks, decide isomorphism: two C-sets with
/// the same rank pattern but different values have different forms, and
/// floats compare exactly (`0.0` and `-0.0` differ).
#[test]
fn canonical_forms_distinguish_values_with_equal_ranks() {
    let mut b = Schema::builder();
    let x = b.object("X");
    b.attribute("value", x, AttrType::Float);
    let schema = Arc::new(b.build().unwrap());
    let form = |values: [f64; 2]| {
        let data = CSetData {
            sizes: vec![2],
            maps: vec![],
            attributes: vec![values.iter().map(|&v| AttrValue::Float(v)).collect()],
        };
        let x = ValidatedCSet::new(Arc::clone(&schema), data).unwrap();
        x.analyze(&Budget::default()).unwrap().canonical_form
    };
    assert_ne!(form([1.0, 2.0]), form([1.0, 3.0]));
    assert_eq!(form([1.0, 2.0]), form([2.0, 1.0]));
    assert_ne!(form([0.0, 1.0]), form([-0.0, 1.0]));
    let nan = CSetData {
        sizes: vec![1],
        maps: vec![],
        attributes: vec![vec![AttrValue::Float(f64::NAN)]],
    };
    assert!(ValidatedCSet::new(schema, nan).is_err());
}

/// Random C-sets over a schema with three objects and a commuting square,
/// and random relabellings: equal forms and orders, and the returned
/// isomorphism passes its check. A perturbed copy is either isomorphic (and
/// then the map checks) or gets `None`.
#[test]
fn relabelling_and_certified_isomorphisms() {
    let mut b = Schema::builder();
    let (t, e, v) = (b.object("T"), b.object("E"), b.object("V"));
    let (d0, d1) = (b.morphism("d0", t, e), b.morphism("d1", t, e));
    let (s, r) = (b.morphism("s", e, v), b.morphism("t", e, v));
    b.equation(Path::new(t, [d0, s]), Path::new(t, [d1, s]));
    let _ = r;
    let schema = Arc::new(b.build().unwrap());
    let mut state = 7u64;
    let mut below = |n: usize| {
        state = state
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        ((state >> 33) % n.max(1) as u64) as u32
    };
    let budget = Budget::default();
    let trials = if cfg!(debug_assertions) { 20 } else { 120 };
    for _ in 0..trials {
        let sizes = vec![
            1 + below(6) as usize,
            1 + below(8) as usize,
            1 + below(5) as usize,
        ];
        // Build d0, d1 so the equation holds: d1's edge has the same source.
        let s_map: Vec<u32> = (0..sizes[1]).map(|_| below(sizes[2])).collect();
        let d0_map: Vec<u32> = (0..sizes[0]).map(|_| below(sizes[1])).collect();
        let d1_map: Vec<u32> = d0_map
            .iter()
            .map(|&edge| {
                let same: Vec<u32> = (0..sizes[1] as u32)
                    .filter(|&k| s_map[k as usize] == s_map[edge as usize])
                    .collect();
                same[below(same.len()) as usize]
            })
            .collect();
        let t_map: Vec<u32> = (0..sizes[1]).map(|_| below(sizes[2])).collect();
        let data = CSetData {
            sizes: sizes.clone(),
            maps: vec![d0_map, d1_map, s_map, t_map],
            attributes: vec![],
        };
        let sigma: Vec<Vec<u32>> = sizes
            .iter()
            .map(|&n| {
                let mut p: Vec<u32> = (0..n as u32).collect();
                for i in (1..n).rev() {
                    p.swap(i, below(i + 1) as usize);
                }
                p
            })
            .collect();
        let (maps, attributes) = relabelled(&schema, &data, &sigma);
        let x = ValidatedCSet::new(Arc::clone(&schema), data.clone()).unwrap();
        let y = ValidatedCSet::new(
            Arc::clone(&schema),
            CSetData {
                sizes: sizes.clone(),
                maps,
                attributes,
            },
        )
        .unwrap();
        let (ax, ay) = (x.analyze(&budget).unwrap(), y.analyze(&budget).unwrap());
        assert_eq!(ax.canonical_form, ay.canonical_form);
        assert_eq!(ax.automorphisms.order(), ay.automorphisms.order());
        let map = x.isomorphism_to(&y, &budget).unwrap().expect("isomorphic");
        assert!(map.is_isomorphism(&x, &y));
        // Perturb the free map t at one edge.
        let mut perturbed = data;
        let edge = below(sizes[1]) as usize;
        perturbed.maps[3][edge] = (perturbed.maps[3][edge] + 1) % sizes[2] as u32;
        let z = ValidatedCSet::new(Arc::clone(&schema), perturbed).unwrap();
        match x.isomorphism_to(&z, &budget).unwrap() {
            Some(map) => assert!(map.is_isomorphism(&x, &z)),
            None => assert_ne!(
                ax.canonical_form,
                z.analyze(&budget).unwrap().canonical_form
            ),
        }
    }
}

/// The checks of `Schema` and `ValidatedCSet`, and the empty C-set.
#[test]
fn validation_rejects_ill_formed_input() {
    let mut b = Schema::builder();
    let (v, e) = (b.object("V"), b.object("E"));
    let src = b.morphism("src", e, v);
    b.equation(Path::new(v, [src]), Path::identity(v));
    assert!(matches!(
        b.build(),
        Err(caylex_cset::Error::PathNotComposable { .. })
    ));
    let (schema, x, _) = endomorphisms();
    let bad_range = CSetData {
        sizes: vec![2],
        maps: vec![vec![0, 2]],
        attributes: vec![],
    };
    assert!(matches!(
        ValidatedCSet::new(Arc::clone(&schema), bad_range),
        Err(caylex_cset::Error::ImageOutOfRange { .. })
    ));
    let bad_length = CSetData {
        sizes: vec![2],
        maps: vec![vec![0]],
        attributes: vec![],
    };
    assert!(ValidatedCSet::new(Arc::clone(&schema), bad_length).is_err());
    let empty = ValidatedCSet::new(
        Arc::clone(&schema),
        CSetData {
            sizes: vec![0],
            maps: vec![vec![]],
            attributes: vec![],
        },
    )
    .unwrap();
    let analysis = empty.analyze(&Budget::default()).unwrap();
    assert_eq!(analysis.automorphisms.order().to_string(), "1");
    assert!(analysis.automorphisms.orbits(x).is_empty());
    // An element map of the wrong shape is not an isomorphism.
    assert!(!ElementMap { maps: vec![] }.is_isomorphism(&empty, &empty));
}
