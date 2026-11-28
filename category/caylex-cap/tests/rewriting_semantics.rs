//! Rewriting of graphs under the three semantics against independent
//! answers: the matches against the full list of homomorphisms filtered by
//! each condition (the gluing conditions, the absence of a conflict), the
//! context of SqPO against every sub-`C`-set of the target (the largest one
//! whose preimage is the kept part), the pair of domains of SPO against
//! every pair of sub-`C`-sets (the largest valid one), the agreements of
//! the semantics where their conditions overlap, and examples of deletion,
//! dangling and conflicts.
use caylex_cap::homsearch::{self, SearchOptions};
use caylex_cap::rewriting::{self, MatchOptions, Rule, Semantics};
use caylex_cap::{CSet, Copresheaves, Error, IsomorphismTests, NaturalMap};
use caylex_fincat::{Copresheaf, ValidatedFinCat};
use std::sync::Arc;

const LIMIT: usize = 1 << 16;

/// `E ⇉ V`: objects `0 = E`, `1 = V`; morphisms `0 = id_E`, `1 = id_V`, `2
/// = src`, `3 = tgt`.
fn schema() -> Arc<ValidatedFinCat> {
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

fn graph(c: &Arc<ValidatedFinCat>, v: usize, edges: &[(u32, u32)]) -> CSet {
    let (s, t): (Vec<u32>, Vec<u32>) = edges.iter().copied().unzip();
    let e = edges.len();
    let maps = vec![(0..e as u32).collect(), (0..v as u32).collect(), s, t];
    Arc::new(Copresheaf::new(Arc::clone(c), vec![e, v], maps).unwrap())
}

fn map(x: &CSet, y: &CSet, edges: Vec<u32>, vertices: Vec<u32>) -> NaturalMap {
    NaturalMap::new(Arc::clone(x), Arc::clone(y), vec![edges, vertices]).unwrap()
}

/// The rules: `(L, K, R, l, r)` as graphs and maps.
fn rules(c: &Arc<ValidatedFinCat>, graphs: &Copresheaves) -> Vec<Rule> {
    let mut out = Vec::new();
    let mut rule = |l: CSet, k: CSet, r: CSet, lk: [Vec<u32>; 2], rk: [Vec<u32>; 2]| {
        let [le, lv] = lk;
        let [re, rv] = rk;
        let left = map(&k, &l, le, lv);
        let right = map(&k, &r, re, rv);
        out.push(Rule::new(graphs, left, right).unwrap());
    };
    let empty = graph(c, 0, &[]);
    let point = graph(c, 1, &[]);
    let two = graph(c, 2, &[]);
    let edge = graph(c, 2, &[(0, 1)]);
    let lp = graph(c, 1, &[(0, 0)]);
    // Delete a vertex.
    rule(
        point.clone(),
        empty.clone(),
        empty.clone(),
        [vec![], vec![]],
        [vec![], vec![]],
    );
    // Delete an edge, keep its ends.
    rule(
        edge.clone(),
        two.clone(),
        two.clone(),
        [vec![], vec![0, 1]],
        [vec![], vec![0, 1]],
    );
    // Merge two vertices.
    rule(
        two.clone(),
        two.clone(),
        point.clone(),
        [vec![], vec![0, 1]],
        [vec![], vec![0, 0]],
    );
    // Add a loop at a vertex.
    rule(
        point.clone(),
        point.clone(),
        lp.clone(),
        [vec![], vec![0]],
        [vec![], vec![0]],
    );
    // Delete the second of two vertices and add a loop at the first.
    rule(
        two.clone(),
        point.clone(),
        lp.clone(),
        [vec![], vec![0]],
        [vec![], vec![0]],
    );
    // Delete an edge and its target, keep its source.
    rule(
        edge.clone(),
        point.clone(),
        point.clone(),
        [vec![], vec![0]],
        [vec![], vec![0]],
    );
    // Delete two vertices (a match identifying them fails identification
    // but has no conflict).
    rule(
        two.clone(),
        empty.clone(),
        empty.clone(),
        [vec![], vec![]],
        [vec![], vec![]],
    );
    out
}

fn targets(c: &Arc<ValidatedFinCat>) -> Vec<CSet> {
    vec![
        graph(c, 1, &[]),
        graph(c, 2, &[(0, 1)]),
        graph(c, 3, &[(0, 1), (1, 2)]),
        graph(c, 3, &[(0, 1), (1, 2), (2, 0)]),
        graph(c, 2, &[(0, 0), (0, 1), (1, 0)]),
        graph(c, 3, &[(0, 1), (0, 1), (2, 2)]),
    ]
}

/// `deleted[c][x]` for the pattern of a rule.
fn deleted(rule: &Rule) -> Vec<Vec<bool>> {
    let l = rule.left();
    (0..2)
        .map(|c| {
            let mut out = vec![true; l.range().size(c as u32)];
            for &x in &l.components()[c] {
                out[x as usize] = false;
            }
            out
        })
        .collect()
}

/// Whether some value of the match is the image of a kept and of a deleted
/// element.
fn conflict(rule: &Rule, m: &NaturalMap) -> bool {
    let gone = deleted(rule);
    (0..2).any(|c| {
        let images = &m.components()[c];
        (0..images.len())
            .any(|x| (0..images.len()).any(|y| images[x] == images[y] && gone[c][x] && !gone[c][y]))
    })
}

/// Every sub-`C`-set of a graph, as marks `[edges, vertices]`.
fn sub_csets(x: &CSet) -> Vec<Vec<Vec<bool>>> {
    let (e, v) = (x.size(0), x.size(1));
    let (src, tgt) = (x.map(2), x.map(3));
    let mut out = Vec::new();
    for vm in 0u32..1 << v {
        for em in 0u32..1 << e {
            let ve: Vec<bool> = (0..v).map(|i| vm >> i & 1 == 1).collect();
            let ee: Vec<bool> = (0..e).map(|i| em >> i & 1 == 1).collect();
            let closed = (0..e).all(|i| !ee[i] || (ve[src[i] as usize] && ve[tgt[i] as usize]));
            if closed {
                out.push(vec![ee, ve]);
            }
        }
    }
    out
}

/// The image of a monic natural map as marks.
fn image(inclusion: &NaturalMap) -> Vec<Vec<bool>> {
    (0..2)
        .map(|c| {
            let mut out = vec![false; inclusion.range().size(c as u32)];
            for &x in &inclusion.components()[c] {
                out[x as usize] = true;
            }
            out
        })
        .collect()
}

fn inside(a: &[Vec<bool>], b: &[Vec<bool>]) -> bool {
    a.iter()
        .zip(b)
        .all(|(a, b)| a.iter().zip(b).all(|(&x, &y)| !x || y))
}

#[test]
fn matches_are_the_filtered_homomorphisms() {
    let c = schema();
    let graphs = Copresheaves::new(Arc::clone(&c));
    for rule in rules(&c, &graphs) {
        for g in targets(&c) {
            for monic in [false, true] {
                let options = if monic {
                    SearchOptions::monic()
                } else {
                    SearchOptions::default()
                };
                let all =
                    homsearch::homomorphisms(&graphs, rule.pattern(), &g, &options, LIMIT).unwrap();
                let dpo: Vec<NaturalMap> = all
                    .iter()
                    .filter(|m| {
                        rewriting::gluing_conditions(&graphs, rule.left(), m)
                            .unwrap()
                            .is_none()
                    })
                    .cloned()
                    .collect();
                let sqpo: Vec<NaturalMap> = all
                    .iter()
                    .filter(|m| !conflict(&rule, m))
                    .cloned()
                    .collect();
                for (semantics, expected) in [
                    (Semantics::Dpo, dpo),
                    (Semantics::Sqpo, sqpo),
                    (Semantics::Spo, all.clone()),
                ] {
                    let found = rewriting::matches_with(
                        &graphs,
                        &rule,
                        &g,
                        &MatchOptions::new(semantics, monic),
                        LIMIT,
                    )
                    .unwrap();
                    assert_eq!(found, expected, "{semantics:?}, monic {monic}");
                    for m in &found {
                        assert_eq!(
                            rewriting::applicability(&graphs, &rule, m, semantics).unwrap(),
                            None
                        );
                    }
                }
            }
        }
    }
}

#[test]
fn the_sqpo_context_is_the_largest_with_the_kept_preimage() {
    let c = schema();
    let graphs = Copresheaves::new(Arc::clone(&c));
    let mut applied = 0;
    for rule in rules(&c, &graphs) {
        for g in targets(&c) {
            let all = homsearch::homomorphisms(
                &graphs,
                rule.pattern(),
                &g,
                &SearchOptions::default(),
                LIMIT,
            )
            .unwrap();
            let kept = image(rule.left());
            for m in &all {
                let fpbc = rewriting::final_pullback_complement(&graphs, rule.left(), m);
                if conflict(&rule, m) {
                    assert!(matches!(fpbc, Err(Error::NotWellDefined(_))));
                    continue;
                }
                applied += 1;
                let (k, d) = fpbc.unwrap();
                assert!(graphs.is_monomorphism(&d).unwrap());
                // The square commutes and is a pullback: `m⁻¹(D) = l(K)`.
                assert_eq!(
                    rewriting_compose(&graphs, &k, &d),
                    rewriting_compose(&graphs, rule.left(), m)
                );
                let context = image(&d);
                let preimage = |s: &[Vec<bool>]| -> Vec<Vec<bool>> {
                    (0..2)
                        .map(|c| {
                            m.components()[c]
                                .iter()
                                .map(|&g| s[c][g as usize])
                                .collect()
                        })
                        .collect()
                };
                assert_eq!(preimage(&context), kept);
                // Every sub-`C`-set whose preimage lies in the kept part lies
                // in the context.
                for s in sub_csets(&g) {
                    if inside(&preimage(&s), &kept) {
                        assert!(inside(&s, &context));
                    }
                }
                // With the gluing conditions it is the pushout complement.
                if rewriting::gluing_conditions(&graphs, rule.left(), m)
                    .unwrap()
                    .is_none()
                {
                    let (k2, d2) = rewriting::pushout_complement(&graphs, rule.left(), m).unwrap();
                    assert_eq!((k, d), (k2, d2));
                    let dpo = rewriting::rewrite_match(&graphs, &rule, m).unwrap();
                    let sqpo =
                        rewriting::rewrite_match_with(&graphs, &rule, m, Semantics::Sqpo).unwrap();
                    assert_eq!(dpo.result, sqpo.result);
                    assert_eq!(dpo.comatch, sqpo.comatch);
                }
            }
        }
    }
    assert!(applied > 50);
}

fn rewriting_compose(graphs: &Copresheaves, f: &NaturalMap, g: &NaturalMap) -> NaturalMap {
    use caylex_cap::Category;
    graphs.pre_compose(f, g).unwrap()
}

#[test]
fn the_spo_domains_are_the_largest_valid_pair() {
    let c = schema();
    let graphs = Copresheaves::new(Arc::clone(&c));
    for rule in rules(&c, &graphs) {
        for g in targets(&c) {
            let all = homsearch::homomorphisms(
                &graphs,
                rule.pattern(),
                &g,
                &SearchOptions::default(),
                LIMIT,
            )
            .unwrap();
            let gone = deleted(&rule);
            let r = rule.right();
            let lm = |m: &NaturalMap| rewriting_compose(&graphs, rule.left(), m);
            for m in &all {
                let spo = rewriting::rewrite_match_with(&graphs, &rule, m, Semantics::Spo).unwrap();
                let d = image(&spo.context_into_target);
                let r0 = image(&spo.kept_replacement);
                let k0 = image(&spo.kept_interface);
                let into_g = lm(m);
                // Validity of a pair `(D, R₀)`.
                let valid = |d: &[Vec<bool>], r0: &[Vec<bool>]| -> bool {
                    let avoids = (0..2).all(|c| {
                        m.components()[c]
                            .iter()
                            .enumerate()
                            .all(|(x, &g)| !gone[c][x] || !d[c][g as usize])
                    });
                    let agree = (0..2).all(|c| {
                        into_g.components()[c]
                            .iter()
                            .zip(&r.components()[c])
                            .all(|(&g, &y)| d[c][g as usize] == r0[c][y as usize])
                    });
                    avoids && agree
                };
                assert!(valid(&d, &r0));
                for s in sub_csets(&g) {
                    for t in sub_csets(rule.replacement()) {
                        if valid(&s, &t) {
                            assert!(inside(&s, &d) && inside(&t, &r0));
                        }
                    }
                }
                // `K₀` is the preimage of `D`.
                let expected_k0: Vec<Vec<bool>> = (0..2)
                    .map(|c| {
                        into_g.components()[c]
                            .iter()
                            .map(|&g| d[c][g as usize])
                            .collect()
                    })
                    .collect();
                assert_eq!(k0, expected_k0);
                // Without a conflict SPO is SqPO.
                if !conflict(&rule, m) {
                    let sqpo =
                        rewriting::rewrite_match_with(&graphs, &rule, m, Semantics::Sqpo).unwrap();
                    assert_eq!(spo.context_into_target, sqpo.context_into_target);
                    assert_eq!(spo.result, sqpo.result);
                    assert_eq!(spo.comatch, sqpo.comatch);
                }
            }
        }
    }
}

#[test]
fn deletion_dangling_and_conflicts() {
    let c = schema();
    let graphs = Copresheaves::new(Arc::clone(&c));
    let rules = rules(&c, &graphs);
    let (delete_vertex, delete_and_loop) = (&rules[0], &rules[4]);
    // A vertex with an edge: DPO refuses (dangling), SqPO and SPO delete the
    // vertex and the edge.
    let g = graph(&c, 2, &[(0, 1)]);
    let at_target = map(delete_vertex.pattern(), &g, vec![], vec![1]);
    assert_eq!(
        rewriting::applicability(&graphs, delete_vertex, &at_target, Semantics::Dpo).unwrap(),
        Some("dangling: an element that is kept maps to one the rule deletes")
    );
    for semantics in [Semantics::Sqpo, Semantics::Spo] {
        let out =
            rewriting::rewrite_match_with(&graphs, delete_vertex, &at_target, semantics).unwrap();
        assert_eq!(out.result.sizes(), &[0, 1]);
    }
    assert!(matches!(
        rewriting::rewrite_match_with(&graphs, delete_vertex, &at_target, Semantics::Dpo),
        Err(Error::NotWellDefined(_))
    ));
    // A conflict: both vertices of the pattern onto one vertex. SqPO
    // refuses; SPO deletes the vertex, and with it the loop that `R` would
    // attach to it.
    let point = graph(&c, 1, &[]);
    let squash = map(delete_and_loop.pattern(), &point, vec![], vec![0, 0]);
    assert!(matches!(
        rewriting::rewrite_match_with(&graphs, delete_and_loop, &squash, Semantics::Sqpo),
        Err(Error::NotWellDefined(_))
    ));
    let spo =
        rewriting::rewrite_match_with(&graphs, delete_and_loop, &squash, Semantics::Spo).unwrap();
    assert_eq!(spo.result.sizes(), &[0, 0]);
    assert_eq!(spo.kept_interface.source().sizes(), &[0, 0]);
    assert_eq!(spo.kept_replacement.source().sizes(), &[0, 0]);
    // Without the conflict the loop is added at the kept vertex.
    let two = graph(&c, 2, &[]);
    let apart = map(delete_and_loop.pattern(), &two, vec![], vec![0, 1]);
    let spo =
        rewriting::rewrite_match_with(&graphs, delete_and_loop, &apart, Semantics::Spo).unwrap();
    assert_eq!(spo.result.sizes(), &[1, 1]);
    // A non-monic DPO match: merging a vertex with itself.
    let merge = &rules[2];
    let same = map(merge.pattern(), &point, vec![], vec![0, 0]);
    let out = rewriting::rewrite_match(&graphs, merge, &same).unwrap();
    assert_eq!(out.result.sizes(), &[0, 1]);
    let non_monic = rewriting::matches_with(
        &graphs,
        merge,
        &point,
        &MatchOptions::new(Semantics::Dpo, false),
        LIMIT,
    )
    .unwrap();
    assert_eq!(non_monic, vec![same]);
    // `rewrite_with` takes the first match.
    let (m, out) = rewriting::rewrite_with(
        &graphs,
        delete_vertex,
        &g,
        &MatchOptions::new(Semantics::Spo, true),
    )
    .unwrap()
    .unwrap();
    assert_eq!(m.components()[1], vec![0]);
    assert_eq!(out.result.sizes(), &[0, 1]);
}
