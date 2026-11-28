//! The audit of the `C`-set side of round 5 (homomorphism search, DPO
//! rewriting, exponentials, data migration), on graphs and on schemas with
//! composites that are not identities: reflexive graphs, `B(Z/3)`,
//! `B(Z/4)`, the monoid `T_2` of all maps `{0, 1} → {0, 1}`, the chain `0 →
//! 1 → 2`, and discrete categories.
//!
//! - **Against the algorithms of fa69d4b**, written here on the public API:
//!   the search (its breadth-first order and values `0, 1, …`, its
//!   constraints), the matches (every monic match, then the gluing
//!   conditions), the exponential (`B^A`, `ev`, `λ`). The new versions
//!   must agree element by element and in order, and error by error.
//! - **Against independent answers:** a brute-force listing of the natural
//!   maps (every family of maps, naturality on every morphism, not only the
//!   generators); a brute-force search for pushout complements among all
//!   sub-`C`-sets (existence ⟺ the gluing conditions, and uniqueness);
//!   rewriting by hand; `Hom(X × A, B) ≅ Hom(X, B^A)` as an explicit
//!   bijection; `B^A` of `Z/n`-sets against the conjugation action on all
//!   maps `A → B`; `Σ` and `Π` against sums and products (discrete
//!   categories), orbits and fixed points (`Z/n`), induction and
//!   coinduction; the actions on morphisms, units and counits as the unique
//!   maps of the universal properties (found among all natural maps).
//! - **Regressions** for the errors found: a search deeper than the
//!   thread's stack, natural maps of another category given to a rule, the
//!   gluing conditions and the monomorphism tests, and a transpose along a
//!   product cone that is not the standard one.
use caylex_cap::homsearch::{self, SearchOptions};
use caylex_cap::migration::{
    LeftPushforward, PiCounit, PiUnit, RightPushforward, SigmaCounit, SigmaUnit,
};
use caylex_cap::rewriting::{self, Rule};
use caylex_cap::{
    CSet, CartesianClosed, CartesianMonoidal, Category, Cone, Copresheaves, Error, FiniteHomSets,
    Functor, HasCoequalizers, HasDirectProducts, HasPushouts, IsomorphismTests, NaturalMap,
    NaturalTransformation, check,
};
use caylex_fincat::{Copresheaf, FinFunctor, ValidatedFinCat};
use std::collections::{HashMap, HashSet};
use std::sync::Arc;

const LIMIT: usize = 1 << 16;

type Components = Vec<Vec<u32>>;

struct Rng(u64);
impl Rng {
    fn below(&mut self, n: usize) -> u32 {
        self.0 = self
            .0
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        ((self.0 >> 33) % n.max(1) as u64) as u32
    }
}

// ---------------------------------------------------------------------
// Schemas.

/// `E ⇉ V`: `0 = id_E`, `1 = id_V`, `2 = src`, `3 = tgt`.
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

/// Reflexive graphs: `0 = id_E`, `1 = id_V`, `2 = src`, `3 = tgt`, `4 =
/// refl`, `5 = src ; refl`, `6 = tgt ; refl`, with `refl ; src = refl ; tgt
/// = id_V`.
fn reflexive_graphs() -> Arc<ValidatedFinCat> {
    let (dom, cod) = (vec![0, 1, 0, 0, 1, 0, 0], vec![0, 1, 1, 1, 0, 0, 0]);
    let (d, k) = (dom.clone(), cod.clone());
    Arc::new(
        ValidatedFinCat::from_fn(2, dom, cod, vec![0, 1], move |f, g| {
            if k[f as usize] != d[g as usize] {
                return None;
            }
            Some(match (f, g) {
                (0 | 1, g) => g,
                (f, 0 | 1) => f,
                (2, 4) => 5,
                (3, 4) => 6,
                (4, 2 | 3) => 1,
                (4, 5 | 6) => 4,
                (5, 2 | 3) => 2,
                (6, 2 | 3) => 3,
                (5, _) => 5,
                (6, _) => 6,
                _ => unreachable!("not composable"),
            })
        })
        .unwrap(),
    )
}

/// `B(Z/n)`, the morphism `k` acting as `k`.
fn cyclic(n: u32) -> Arc<ValidatedFinCat> {
    let table: Vec<Vec<u32>> = (0..n)
        .map(|a| (0..n).map(|b| (a + b) % n).collect())
        .collect();
    Arc::new(ValidatedFinCat::monoid(&table, 0).unwrap())
}

/// The monoid `T_2` of all maps `{0, 1} → {0, 1}`: `φ` is `2 φ(0) + φ(1)`
/// (so `1 = id`, `2 = swap`), with `φ ; ψ = ψ ∘ φ`.
fn t2() -> Arc<ValidatedFinCat> {
    let decode = |a: u32| [a / 2, a % 2];
    let table: Vec<Vec<u32>> = (0..4)
        .map(|a| {
            (0..4)
                .map(|b| {
                    let (phi, psi) = (decode(a), decode(b));
                    2 * psi[phi[0] as usize] + psi[phi[1] as usize]
                })
                .collect()
        })
        .collect();
    Arc::new(ValidatedFinCat::monoid(&table, 1).unwrap())
}

fn chain(n: usize) -> Arc<ValidatedFinCat> {
    Arc::new(ValidatedFinCat::preorder(n, |a, b| a <= b).unwrap())
}

fn discrete(n: usize) -> Arc<ValidatedFinCat> {
    Arc::new(ValidatedFinCat::preorder(n, |a, b| a == b).unwrap())
}

fn point() -> Arc<ValidatedFinCat> {
    discrete(1)
}

fn schemas() -> Vec<(&'static str, Arc<ValidatedFinCat>)> {
    vec![
        ("graphs", graphs()),
        ("reflexive graphs", reflexive_graphs()),
        ("Z/3", cyclic(3)),
        ("Z/4", cyclic(4)),
        ("T_2", t2()),
        ("chain", chain(3)),
        ("discrete", discrete(2)),
    ]
}

// ---------------------------------------------------------------------
// C-sets.

fn graph(c: &Arc<ValidatedFinCat>, v: usize, edges: &[(u32, u32)]) -> CSet {
    let (s, t): (Vec<u32>, Vec<u32>) = edges.iter().copied().unzip();
    Arc::new(Copresheaf::extend(Arc::clone(c), vec![edges.len(), v], &[2, 3], vec![s, t]).unwrap())
}

fn set(c: &Arc<ValidatedFinCat>, n: usize) -> CSet {
    Arc::new(Copresheaf::new(Arc::clone(c), vec![n], vec![(0..n as u32).collect()]).unwrap())
}

/// The `Z/n`-set on `0..m` where `1` acts by `sigma`.
fn z_set(c: &Arc<ValidatedFinCat>, sigma: &[u32]) -> CSet {
    let mut maps: Vec<Vec<u32>> = vec![(0..sigma.len() as u32).collect()];
    for k in 1..c.morphism_count() {
        let next = maps[k - 1].iter().map(|&x| sigma[x as usize]).collect();
        maps.push(next);
    }
    Arc::new(Copresheaf::new(Arc::clone(c), vec![sigma.len()], maps).unwrap())
}

fn map(x: &CSet, y: &CSet, components: Components) -> NaturalMap {
    NaturalMap::new(Arc::clone(x), Arc::clone(y), components).unwrap()
}

/// `C(a, d)` for every `a`, `d`, in increasing order.
fn homs(c: &ValidatedFinCat) -> Vec<Vec<Vec<u32>>> {
    let o = c.object_count();
    let mut hom = vec![vec![Vec::new(); o]; o];
    for a in 0..o as u32 {
        for &g in c.leaving(a) {
            hom[a as usize][c.cod(g) as usize].push(g);
        }
    }
    hom
}

/// The free `C`-set on `counts[a]` generators at each `a`: the elements at
/// `d` are `(a, j, g: a → d)`, `f` acting by `g ↦ g ; f`.
fn free(c: &Arc<ValidatedFinCat>, counts: &[usize]) -> CSet {
    let hom = homs(c);
    let o = c.object_count();
    let mut position = vec![0u32; c.morphism_count()];
    for row in &hom {
        for list in row {
            for (i, &g) in list.iter().enumerate() {
                position[g as usize] = i as u32;
            }
        }
    }
    let mut offset = vec![vec![0usize; o]; o];
    let mut sizes = vec![0usize; o];
    for (a, &count) in counts.iter().enumerate() {
        offset[a].copy_from_slice(&sizes);
        for (size, list) in sizes.iter_mut().zip(&hom[a]) {
            *size += count * list.len();
        }
    }
    let maps = (0..c.morphism_count() as u32)
        .map(|f| {
            let (d, e) = (c.dom(f) as usize, c.cod(f) as usize);
            let mut images = Vec::with_capacity(sizes[d]);
            for a in 0..o {
                let m = hom[a][e].len();
                for j in 0..counts[a] {
                    for &g in &hom[a][d] {
                        let h = c.then(g, f).unwrap();
                        images.push((offset[a][e] + j * m + position[h as usize] as usize) as u32);
                    }
                }
            }
            images
        })
        .collect();
    Arc::new(Copresheaf::new(Arc::clone(c), sizes, maps).unwrap())
}

/// The natural map `free(counts) → y` sending the `j`-th generator at `a`
/// to `choice[a][j] ∈ y(a)` (the Yoneda lemma).
fn from_free(
    c: &Arc<ValidatedFinCat>,
    counts: &[usize],
    y: &CSet,
    choice: &[Vec<u32>],
) -> NaturalMap {
    let hom = homs(c);
    let x = free(c, counts);
    let components = (0..c.object_count())
        .map(|d| {
            let mut component = Vec::new();
            for (a, generators) in choice.iter().enumerate() {
                for &image in &generators[..counts[a]] {
                    for &g in &hom[a][d] {
                        component.push(y.map(g)[image as usize]);
                    }
                }
            }
            component
        })
        .collect();
    map(&x, y, components)
}

/// A random `C`-set: a free one on a few generators, divided by a few
/// random relations `u ~ v` (a coequalizer of two maps out of a free
/// `C`-set).
fn random_cset(
    c: &Arc<ValidatedFinCat>,
    rng: &mut Rng,
    generators: usize,
    relations: usize,
) -> CSet {
    let o = c.object_count();
    let mut counts = vec![0usize; o];
    for _ in 0..generators {
        counts[rng.below(o) as usize] += 1;
    }
    let f = free(c, &counts);
    let mut rel_counts = vec![0usize; o];
    let mut left = vec![Vec::new(); o];
    let mut right = vec![Vec::new(); o];
    for _ in 0..relations {
        let a = rng.below(o) as usize;
        if f.size(a as u32) == 0 {
            continue;
        }
        rel_counts[a] += 1;
        left[a].push(rng.below(f.size(a as u32)));
        right[a].push(rng.below(f.size(a as u32)));
    }
    let cat = Copresheaves::new(Arc::clone(c));
    let p = from_free(c, &rel_counts, &f, &left);
    let q = from_free(c, &rel_counts, &f, &right);
    cat.coequalizer(&[p, q]).unwrap().vertex
}

/// The total number of elements.
fn total(x: &CSet) -> usize {
    x.sizes().iter().sum()
}

/// A few random `C`-sets, the first empty, each with at most `most`
/// elements (small enough to search by brute force).
fn samples(c: &Arc<ValidatedFinCat>, rng: &mut Rng, count: usize, most: usize) -> Vec<CSet> {
    let cat = Copresheaves::new(Arc::clone(c));
    let mut out = vec![cat_initial(&cat)];
    while out.len() < count {
        let generators = 1 + rng.below(3) as usize;
        let relations = rng.below(3) as usize;
        let x = random_cset(c, rng, generators, relations);
        if total(&x) <= most {
            out.push(x);
        }
    }
    out
}

fn cat_initial(cat: &Copresheaves) -> CSet {
    use caylex_cap::HasInitialObject;
    cat.initial_object().unwrap()
}

// ---------------------------------------------------------------------
// The search of fa69d4b, written on the public API.

struct OldSearch<'a> {
    y: &'a CSet,
    variables: Vec<(usize, u32)>,
    offsets: Vec<usize>,
    out_arcs: Vec<Vec<(usize, usize, u32)>>,
    in_arcs: Vec<Vec<(usize, usize, u32)>>,
    order: Vec<usize>,
    values: Vec<u32>,
    taken: Vec<Vec<u32>>,
    unassigned: Vec<usize>,
    untaken: Vec<usize>,
    trail: Vec<usize>,
    monic: bool,
    epic: bool,
}

const FREE: u32 = u32::MAX;

impl<'a> OldSearch<'a> {
    fn new(x: &'a CSet, y: &'a CSet, options: &SearchOptions) -> Self {
        let c = &**x.category();
        let objects = c.object_count();
        let mut offsets = Vec::new();
        let mut variables = Vec::new();
        for a in 0..objects {
            offsets.push(variables.len());
            variables.extend((0..x.size(a as u32) as u32).map(|e| (a, e)));
        }
        offsets.push(variables.len());
        let n = variables.len();
        let (mut out_arcs, mut in_arcs) = (vec![Vec::new(); n], vec![Vec::new(); n]);
        for &s in c.generating_set() {
            let (a, b) = (c.dom(s) as usize, c.cod(s) as usize);
            for (e, &t) in x.map(s).iter().enumerate() {
                let arc = (offsets[a] + e, offsets[b] + t as usize, s);
                out_arcs[arc.0].push(arc);
                in_arcs[arc.1].push(arc);
            }
        }
        let mut order = Vec::new();
        let mut seen = vec![false; n];
        for start in 0..n {
            if seen[start] {
                continue;
            }
            seen[start] = true;
            order.push(start);
            let mut at = order.len() - 1;
            while at < order.len() {
                let v = order[at];
                at += 1;
                for arc in out_arcs[v].iter().chain(&in_arcs[v]) {
                    for w in [arc.0, arc.1] {
                        if !seen[w] {
                            seen[w] = true;
                            order.push(w);
                        }
                    }
                }
            }
        }
        let monic = options.monic || options.iso;
        let epic = options.epic || options.iso;
        Self {
            y,
            variables,
            offsets,
            out_arcs,
            in_arcs,
            order,
            values: vec![FREE; n],
            taken: (0..objects).map(|a| vec![0; y.size(a as u32)]).collect(),
            unassigned: (0..objects).map(|a| x.size(a as u32)).collect(),
            untaken: (0..objects).map(|a| y.size(a as u32)).collect(),
            trail: Vec::new(),
            monic,
            epic,
        }
    }
    fn assign(&mut self, var: usize, v: u32) -> bool {
        let mut stack = vec![(var, v)];
        while let Some((var, v)) = stack.pop() {
            match self.values[var] {
                FREE => {}
                w if w == v => continue,
                _ => return false,
            }
            let a = self.variables[var].0;
            if self.monic && self.taken[a][v as usize] > 0 {
                return false;
            }
            self.values[var] = v;
            self.trail.push(var);
            if self.taken[a][v as usize] == 0 {
                self.untaken[a] -= 1;
            }
            self.taken[a][v as usize] += 1;
            self.unassigned[a] -= 1;
            if self.epic && self.unassigned[a] < self.untaken[a] {
                return false;
            }
            for &(from, _, s) in &self.in_arcs[var] {
                let w = self.values[from];
                if w != FREE && self.y.map(s)[w as usize] != v {
                    return false;
                }
            }
            for &(_, to, s) in &self.out_arcs[var] {
                stack.push((to, self.y.map(s)[v as usize]));
            }
        }
        true
    }
    fn undo(&mut self, mark: usize) {
        while self.trail.len() > mark {
            let var = self.trail.pop().unwrap();
            let (a, v) = (self.variables[var].0, self.values[var]);
            self.taken[a][v as usize] -= 1;
            if self.taken[a][v as usize] == 0 {
                self.untaken[a] += 1;
            }
            self.unassigned[a] += 1;
            self.values[var] = FREE;
        }
    }
    fn run(&mut self, at: usize, found: &mut dyn FnMut(Components) -> bool) -> bool {
        let mut at = at;
        while at < self.order.len() && self.values[self.order[at]] != FREE {
            at += 1;
        }
        if at == self.order.len() {
            if self.epic && self.untaken.iter().any(|&u| u > 0) {
                return true;
            }
            let components = (0..self.offsets.len() - 1)
                .map(|a| self.values[self.offsets[a]..self.offsets[a + 1]].to_vec())
                .collect();
            return found(components);
        }
        let var = self.order[at];
        let a = self.variables[var].0;
        for v in 0..self.y.size(a as u32) as u32 {
            let mark = self.trail.len();
            if self.assign(var, v) && !self.run(at + 1, found) {
                self.undo(mark);
                return false;
            }
            self.undo(mark);
        }
        true
    }
}

/// fa69d4b's `homomorphisms`, as components.
fn old_homomorphisms(
    x: &CSet,
    y: &CSet,
    options: &SearchOptions,
    limit: usize,
) -> Result<Vec<Components>, Error> {
    let objects = x.category().object_count();
    for (index, &(a, e, v)) in options.initial.iter().enumerate() {
        if a as usize >= objects || e as usize >= x.size(a) || v as usize >= y.size(a) {
            return Err(Error::OutOfRange {
                what: "initial value of a homomorphism search",
                index,
            });
        }
    }
    if options.iso && (0..objects as u32).any(|a| x.size(a) != y.size(a)) {
        return Ok(Vec::new());
    }
    let mut s = OldSearch::new(x, y, options);
    for &(a, e, v) in &options.initial {
        let var = s.offsets[a as usize] + e as usize;
        if !s.assign(var, v) {
            return Ok(Vec::new());
        }
    }
    let mut out = Vec::new();
    let mut overflow = false;
    s.run(0, &mut |components| {
        if out.len() == limit {
            overflow = true;
            return false;
        }
        out.push(components);
        true
    });
    if overflow {
        return Err(Error::LimitExceeded { limit });
    }
    Ok(out)
}

// ---------------------------------------------------------------------
// Brute force.

/// Every family of maps `X(c) → Y(c)` that is natural for every morphism
/// of `C` (not only the generators), in lexicographic order.
fn brute_force_natural(x: &CSet, y: &CSet) -> Vec<Components> {
    let c = &**x.category();
    let objects = c.object_count();
    let slots: Vec<(usize, usize)> = (0..objects)
        .flat_map(|a| (0..x.size(a as u32)).map(move |e| (a, e)))
        .collect();
    let mut values = vec![0u32; slots.len()];
    if slots.iter().any(|&(a, _)| y.size(a as u32) == 0) {
        return Vec::new();
    }
    let mut out = Vec::new();
    loop {
        let mut components: Components = (0..objects).map(|a| vec![0; x.size(a as u32)]).collect();
        for (&(a, e), &v) in slots.iter().zip(&values) {
            components[a][e] = v;
        }
        let natural = (0..c.morphism_count() as u32).all(|f| {
            let (a, b) = (c.dom(f) as usize, c.cod(f) as usize);
            (0..x.size(a as u32))
                .all(|e| components[b][x.map(f)[e] as usize] == y.map(f)[components[a][e] as usize])
        });
        if natural {
            out.push(components);
        }
        // The next tuple (the last slot fastest).
        let mut i = slots.len();
        loop {
            if i == 0 {
                return out;
            }
            i -= 1;
            values[i] += 1;
            if (values[i] as usize) < y.size(slots[i].0 as u32) {
                break;
            }
            values[i] = 0;
        }
    }
}

fn injective(images: &[u32]) -> bool {
    let mut seen = HashSet::new();
    images.iter().all(|v| seen.insert(*v))
}

fn surjective(images: &[u32], size: usize) -> bool {
    images.iter().collect::<HashSet<_>>().len() == size
}

fn satisfies(components: &Components, y: &CSet, options: &SearchOptions) -> bool {
    let monic = options.monic || options.iso;
    let epic = options.epic || options.iso;
    components.iter().enumerate().all(|(a, images)| {
        (!monic || injective(images)) && (!epic || surjective(images, y.size(a as u32)))
    }) && options
        .initial
        .iter()
        .all(|&(a, e, v)| components[a as usize][e as usize] == v)
}

fn components_of(maps: &[NaturalMap]) -> Vec<Components> {
    maps.iter().map(|m| m.components().to_vec()).collect()
}

fn option_sets(x: &CSet, y: &CSet, rng: &mut Rng) -> Vec<SearchOptions> {
    let mut out = vec![
        SearchOptions::default(),
        SearchOptions::monic(),
        SearchOptions::epic(),
        SearchOptions::iso(),
        SearchOptions {
            monic: true,
            epic: true,
            ..SearchOptions::default()
        },
    ];
    let objects = x.category().object_count() as u32;
    for _ in 0..2 {
        let a = rng.below(objects as usize);
        if x.size(a) > 0 && y.size(a) > 0 {
            let (e, v) = (rng.below(x.size(a)), rng.below(y.size(a)));
            out.push(SearchOptions::default().with_initial(a, e, v));
            out.push(SearchOptions::monic().with_initial(a, e, v));
        }
    }
    out
}

// ---------------------------------------------------------------------
// The homomorphism search.

#[test]
fn search_agrees_with_fa69d4b_and_brute_force() {
    let mut rng = Rng(5);
    for (name, c) in schemas() {
        let cat = Copresheaves::new(Arc::clone(&c));
        let xs = samples(&c, &mut rng, 7, 5);
        for x in &xs {
            for y in &xs {
                let all = brute_force_natural(x, y);
                let listed = components_of(&cat.morphisms(x, y, LIMIT).unwrap());
                let as_set = |v: &[Components]| v.iter().cloned().collect::<HashSet<_>>();
                assert_eq!(as_set(&listed), as_set(&all), "{name}: morphisms");
                assert_eq!(listed.len(), all.len(), "{name}: morphisms are distinct");
                for options in option_sets(x, y, &mut rng) {
                    let new = homsearch::homomorphisms(&cat, x, y, &options, LIMIT).unwrap();
                    let new = components_of(&new);
                    let old = old_homomorphisms(x, y, &options, LIMIT).unwrap();
                    assert_eq!(new, old, "{name}: same maps in the same order, {options:?}");
                    let expected: Vec<_> = all
                        .iter()
                        .filter(|m| satisfies(m, y, &options))
                        .cloned()
                        .collect();
                    assert_eq!(as_set(&new), as_set(&expected), "{name}: {options:?}");
                    assert_eq!(new.len(), expected.len(), "{name}: no repeats");
                    let first = homsearch::homomorphism(&cat, x, y, &options).unwrap();
                    assert_eq!(first.map(|m| m.components().to_vec()), new.first().cloned());
                    // The limit, at and below the number of results.
                    for limit in [0, new.len().saturating_sub(1), new.len()] {
                        assert_eq!(
                            homsearch::homomorphisms(&cat, x, y, &options, limit)
                                .map(|m| components_of(&m)),
                            old_homomorphisms(x, y, &options, limit),
                            "{name}: limit {limit}"
                        );
                    }
                }
            }
        }
    }
}

#[test]
fn search_on_larger_graphs_agrees_with_fa69d4b() {
    let c = graphs();
    let cat = Copresheaves::new(Arc::clone(&c));
    let mut rng = Rng(11);
    let random = |rng: &mut Rng, v: usize, e: usize| {
        let edges: Vec<(u32, u32)> = (0..e).map(|_| (rng.below(v), rng.below(v))).collect();
        graph(&c, v, &edges)
    };
    for _ in 0..12 {
        let (v, e) = (1 + rng.below(4) as usize, rng.below(5) as usize);
        let pattern = random(&mut rng, v, e);
        let (v, e) = (6 + rng.below(6) as usize, 8 + rng.below(14) as usize);
        let target = random(&mut rng, v, e);
        for options in [
            SearchOptions::default(),
            SearchOptions::monic(),
            SearchOptions::epic(),
        ] {
            let new = homsearch::homomorphisms(&cat, &pattern, &target, &options, LIMIT);
            let old = old_homomorphisms(&pattern, &target, &options, LIMIT);
            assert_eq!(new.map(|m| components_of(&m)), old);
        }
        // An isomorphism to a relabelling, and its absence after one edge
        // is moved.
        let n = target.size(1);
        let mut relabel: Vec<u32> = (0..n as u32).collect();
        for i in (1..n).rev() {
            relabel.swap(i, rng.below(i + 1) as usize);
        }
        let edges: Vec<(u32, u32)> = (0..target.size(0))
            .map(|e| (target.map(2)[e], target.map(3)[e]))
            .map(|(s, t)| (relabel[s as usize], relabel[t as usize]))
            .rev()
            .collect();
        let copy = graph(&c, n, &edges);
        let iso = homsearch::isomorphism(&cat, &target, &copy)
            .unwrap()
            .unwrap();
        assert!(cat.is_isomorphism(&iso).unwrap());
        let old = old_homomorphisms(&target, &copy, &SearchOptions::iso(), 1).map(|v| v.len());
        let new = homsearch::homomorphisms(&cat, &target, &copy, &SearchOptions::iso(), 1);
        assert_eq!(new.map(|v| v.len()), old);
    }
}

#[test]
fn search_edge_cases() {
    let c = graphs();
    let cat = Copresheaves::new(Arc::clone(&c));
    let empty = graph(&c, 0, &[]);
    let dot = graph(&c, 1, &[]);
    let edge = graph(&c, 2, &[(0, 1)]);
    let none = SearchOptions::default();
    // From the empty graph: one map (the empty one), monic; epic only onto
    // the empty graph.
    for y in [&empty, &dot, &edge] {
        let found = homsearch::homomorphisms(&cat, &empty, y, &none, LIMIT).unwrap();
        assert_eq!(found.len(), 1);
        let monic = homsearch::homomorphisms(&cat, &empty, y, &SearchOptions::monic(), LIMIT);
        assert_eq!(monic.unwrap().len(), 1);
        let epic = homsearch::homomorphisms(&cat, &empty, y, &SearchOptions::epic(), LIMIT);
        assert_eq!(epic.unwrap().len(), usize::from(total(y) == 0));
    }
    // Into the empty graph: none from a non-empty one.
    assert!(!homsearch::is_homomorphic(&cat, &dot, &empty, &none).unwrap());
    // Conflicting initial values, and initial values that break `monic`.
    let two = graph(&c, 2, &[]);
    let conflicting = none.clone().with_initial(1, 0, 0).with_initial(1, 0, 1);
    assert!(!homsearch::is_homomorphic(&cat, &two, &two, &conflicting).unwrap());
    let collide = SearchOptions::monic()
        .with_initial(1, 0, 0)
        .with_initial(1, 1, 0);
    assert!(!homsearch::is_homomorphic(&cat, &two, &two, &collide).unwrap());
    // Out of range: the object, the element, the value.
    for (a, e, v) in [(2, 0, 0), (1, 2, 0), (1, 0, 2)] {
        assert!(matches!(
            homsearch::homomorphism(&cat, &two, &two, &none.clone().with_initial(a, e, v)),
            Err(Error::OutOfRange { index: 0, .. })
        ));
    }
    // C-sets of another category.
    let one = point();
    let sets = Copresheaves::new(Arc::clone(&one));
    let s = set(&one, 2);
    assert_eq!(
        homsearch::homomorphism(&cat, &s, &s, &none).unwrap_err(),
        Error::CategoryMismatch
    );
    assert_eq!(
        homsearch::homomorphism(&sets, &dot, &dot, &none).unwrap_err(),
        Error::CategoryMismatch
    );
}

/// Regression: fa69d4b recursed once per branching element and overflowed
/// the thread's stack (an abort, not a panic) on a discrete `C`-set with
/// 200 000 elements.
#[test]
fn search_deeper_than_the_stack() {
    let c = graphs();
    let cat = Copresheaves::new(Arc::clone(&c));
    let points = graph(&c, 200_000, &[]);
    let dot = graph(&c, 1, &[]);
    let found = homsearch::homomorphism(&cat, &points, &dot, &SearchOptions::default());
    assert!(found.unwrap().is_some());
    let two = graph(&c, 2, &[]);
    let epic = homsearch::homomorphism(&cat, &points, &two, &SearchOptions::epic()).unwrap();
    let epic = epic.unwrap();
    assert_eq!(epic.components()[1][199_999], 1);
    assert!(epic.components()[1][..199_999].iter().all(|&v| v == 0));
}

// ---------------------------------------------------------------------
// Rewriting.

/// The rules over graphs: `(L, K, l)` with `K = R`, `r = id`.
fn rules(c: &Arc<ValidatedFinCat>) -> Vec<(&'static str, Rule)> {
    let cat = Copresheaves::new(Arc::clone(c));
    let g = |v, e: &[(u32, u32)]| graph(c, v, e);
    let rule = |l: NaturalMap| {
        let k = Arc::clone(l.source());
        Rule::new(&cat, l, cat.identity_morphism(&k)).unwrap()
    };
    let edge = g(2, &[(0, 1)]);
    let parallel = g(2, &[(0, 1), (0, 1)]);
    let path = g(3, &[(0, 1), (1, 2)]);
    let looped = g(1, &[(0, 0)]);
    vec![
        (
            "delete an edge",
            rule(map(&g(2, &[]), &edge, vec![vec![], vec![0, 1]])),
        ),
        (
            "delete a vertex",
            rule(map(&g(0, &[]), &g(1, &[]), vec![vec![], vec![]])),
        ),
        (
            "delete an edge and its ends",
            rule(map(&g(0, &[]), &edge, vec![vec![], vec![]])),
        ),
        (
            "delete an edge and its target",
            rule(map(&g(1, &[]), &edge, vec![vec![], vec![0]])),
        ),
        (
            "delete two parallel edges",
            rule(map(&g(2, &[]), &parallel, vec![vec![], vec![0, 1]])),
        ),
        (
            "delete one of two parallel edges",
            rule(map(&edge, &parallel, vec![vec![1], vec![0, 1]])),
        ),
        (
            "delete the middle of a path",
            rule(map(&g(2, &[]), &path, vec![vec![], vec![0, 2]])),
        ),
        (
            "delete a loop",
            rule(map(&g(1, &[]), &looped, vec![vec![], vec![0]])),
        ),
        ("keep everything", rule(cat.identity_morphism(&path))),
    ]
}

/// The sub-`C`-set of `g` of the elements in `mask` (bit `offset(c) + x`),
/// with its inclusion, or `None` if `mask` is not closed under the action.
fn sub_cset(g: &CSet, mask: u64) -> Option<NaturalMap> {
    let c = &**g.category();
    let objects = c.object_count();
    let mut offsets = vec![0usize];
    for a in 0..objects {
        offsets.push(offsets[a] + g.size(a as u32));
    }
    let inside = |a: usize, x: usize| mask >> (offsets[a] + x) & 1 == 1;
    let kept: Vec<Vec<u32>> = (0..objects)
        .map(|a| {
            (0..g.size(a as u32) as u32)
                .filter(|&x| inside(a, x as usize))
                .collect()
        })
        .collect();
    let mut position: Vec<HashMap<u32, u32>> = Vec::new();
    for list in &kept {
        position.push(
            list.iter()
                .enumerate()
                .map(|(i, &x)| (x, i as u32))
                .collect(),
        );
    }
    let mut maps = Vec::new();
    for f in 0..c.morphism_count() as u32 {
        let (a, b) = (c.dom(f) as usize, c.cod(f) as usize);
        let mut images = Vec::new();
        for &x in &kept[a] {
            images.push(*position[b].get(&g.map(f)[x as usize])?);
        }
        maps.push(images);
    }
    let d: CSet = Arc::new(
        Copresheaf::new(
            Arc::clone(g.category()),
            kept.iter().map(Vec::len).collect(),
            maps,
        )
        .ok()?,
    );
    Some(map(&d, g, kept))
}

/// Whether `K –k→ D –d→ G` and `K –l→ L –m→ G` form a pushout: the
/// comparison from the computed pushout of `D ← K → L` is an isomorphism.
fn is_pushout(
    c: &Copresheaves,
    l: &NaturalMap,
    m: &NaturalMap,
    k: &NaturalMap,
    d: &NaturalMap,
) -> bool {
    let diagram = [k.clone(), l.clone()];
    let po = c.pushout(&diagram).unwrap();
    let u = c
        .universal_morphism_from_pushout(&diagram, &po, &[d.clone(), m.clone()])
        .unwrap();
    c.is_isomorphism(&u).unwrap()
}

/// The pushout complements of `l` and `m` among the sub-`C`-sets `D ⊆ G`
/// (every pushout complement is one up to isomorphism, as its `d` is
/// monic), as the masks of `D`.
fn brute_force_complements(c: &Copresheaves, l: &NaturalMap, m: &NaturalMap) -> Vec<u64> {
    let g = m.range();
    let lm = c.pre_compose(l, m).unwrap();
    let mut out = Vec::new();
    for mask in 0..1u64 << total(g) {
        let Some(d) = sub_cset(g, mask) else { continue };
        // `k` is `l ; m` corestricted to `D`, if it lands there.
        let k: Option<Components> = lm
            .components()
            .iter()
            .zip(d.components())
            .map(|(images, kept)| {
                images
                    .iter()
                    .map(|v| kept.iter().position(|w| w == v).map(|i| i as u32))
                    .collect::<Option<Vec<_>>>()
            })
            .collect();
        let Some(k) = k else { continue };
        let k = map(l.source(), d.source(), k);
        if is_pushout(c, l, m, &k, &d) {
            out.push(mask);
        }
    }
    out
}

fn mask_of(d: &NaturalMap) -> u64 {
    let g = d.range();
    let mut offset = 0;
    let mut mask = 0u64;
    for (a, kept) in d.components().iter().enumerate() {
        for &x in kept {
            mask |= 1 << (offset + x as usize);
        }
        offset += g.size(a as u32);
    }
    mask
}

#[test]
fn gluing_conditions_decide_pushout_complements() {
    let c = graphs();
    let cat = Copresheaves::new(Arc::clone(&c));
    let mut rng = Rng(3);
    let mut targets = vec![
        graph(&c, 1, &[(0, 0)]),
        graph(&c, 2, &[(0, 1)]),
        graph(&c, 1, &[(0, 0), (0, 0)]),
    ];
    while targets.len() < 14 {
        let v = 1 + rng.below(3) as usize;
        let e = rng.below(4) as usize;
        let edges: Vec<(u32, u32)> = (0..e).map(|_| (rng.below(v), rng.below(v))).collect();
        targets.push(graph(&c, v, &edges));
    }
    let (mut exist, mut fail, mut not_monic) = (0, 0, 0);
    for (name, rule) in rules(&c) {
        let l = rule.left();
        for g in &targets {
            // Every match, monic or not.
            for m in cat.morphisms(rule.pattern(), g, LIMIT).unwrap() {
                let found = brute_force_complements(&cat, l, &m);
                match rewriting::gluing_conditions(&cat, l, &m).unwrap() {
                    None => {
                        exist += 1;
                        not_monic += usize::from(!cat.is_monomorphism(&m).unwrap());
                        assert_eq!(found.len(), 1, "{name}: one complement");
                        let (k, d) = rewriting::pushout_complement(&cat, l, &m).unwrap();
                        assert_eq!(found[0], mask_of(&d), "{name}: the same complement");
                        assert!(is_pushout(&cat, l, &m, &k, &d));
                        // The rewrite is the pushout of `D ← K → R`.
                        let r = rewriting::rewrite_match(&cat, &rule, &m).unwrap();
                        let diagram = [r.interface_into_context.clone(), rule.right().clone()];
                        let po = cat.pushout(&diagram).unwrap();
                        let u = cat
                            .universal_morphism_from_pushout(
                                &diagram,
                                &po,
                                &[r.context_into_result.clone(), r.comatch.clone()],
                            )
                            .unwrap();
                        assert!(cat.is_isomorphism(&u).unwrap());
                    }
                    Some(reason) => {
                        fail += 1;
                        assert!(
                            found.is_empty(),
                            "{name}: {reason}, but a complement exists"
                        );
                        assert!(matches!(
                            rewriting::pushout_complement(&cat, l, &m),
                            Err(Error::NotWellDefined(_))
                        ));
                    }
                }
            }
        }
    }
    // Both cases occur, and complements along matches that are not monic.
    assert!(
        exist > 50 && fail > 50 && not_monic > 10,
        "{exist} {fail} {not_monic}"
    );
}

/// fa69d4b's `matches`: every monic match, then the gluing conditions.
fn old_matches(c: &Copresheaves, rule: &Rule, target: &CSet) -> Vec<Components> {
    old_homomorphisms(rule.pattern(), target, &SearchOptions::monic(), LIMIT)
        .unwrap()
        .into_iter()
        .filter(|m| {
            let m = map(rule.pattern(), target, m.clone());
            rewriting::gluing_conditions(c, rule.left(), &m)
                .unwrap()
                .is_none()
        })
        .collect()
}

#[test]
fn matches_agree_with_fa69d4b() {
    let c = graphs();
    let cat = Copresheaves::new(Arc::clone(&c));
    let mut rng = Rng(17);
    for _ in 0..15 {
        let v = 2 + rng.below(8) as usize;
        let e = rng.below(16) as usize;
        let edges: Vec<(u32, u32)> = (0..e).map(|_| (rng.below(v), rng.below(v))).collect();
        let g = graph(&c, v, &edges);
        for (name, rule) in rules(&c) {
            let new = components_of(&rewriting::matches(&cat, &rule, &g, LIMIT).unwrap());
            let old = old_matches(&cat, &rule, &g);
            assert_eq!(new, old, "{name}");
            // `rewrite` uses the first.
            let first = rewriting::rewrite(&cat, &rule, &g).unwrap();
            match (first, old.first()) {
                (None, None) => {}
                (Some((m, r)), Some(expected)) => {
                    assert_eq!(m.components(), &expected[..]);
                    let again = rewriting::rewrite_match(&cat, &rule, &m).unwrap();
                    assert_eq!(again.result, r.result);
                }
                (a, b) => panic!("{name}: {:?} against {b:?}", a.map(|(m, _)| m)),
            }
            // The limit counts the matches returned.
            if !new.is_empty() {
                assert_eq!(
                    rewriting::matches(&cat, &rule, &g, new.len() - 1).unwrap_err(),
                    Error::LimitExceeded {
                        limit: new.len() - 1
                    }
                );
            }
        }
    }
}

#[test]
fn rewriting_by_hand() {
    let c = graphs();
    let cat = Copresheaves::new(Arc::clone(&c));
    let rules = rules(&c);
    let delete_edge = &rules[0].1;
    // Deleting the edges of a triangle one after another: a path with two
    // edges, one edge and a point, three points, then no match.
    let mut g = graph(&c, 3, &[(0, 1), (1, 2), (2, 0)]);
    let expected = [
        graph(&c, 3, &[(0, 1), (1, 2)]),
        graph(&c, 3, &[(0, 1)]),
        graph(&c, 3, &[]),
    ];
    for want in &expected {
        let (_, r) = rewriting::rewrite(&cat, delete_edge, &g).unwrap().unwrap();
        assert!(
            homsearch::isomorphism(&cat, &r.result, want)
                .unwrap()
                .is_some()
        );
        g = r.result;
    }
    assert!(rewriting::rewrite(&cat, delete_edge, &g).unwrap().is_none());

    // A match that is not monic but satisfies the gluing conditions: the
    // edge `0 → 1` onto a loop, both (kept) vertices to its vertex. The
    // loop is deleted, the vertex stays.
    let looped = graph(&c, 1, &[(0, 0)]);
    let m = map(delete_edge.pattern(), &looped, vec![vec![0], vec![0, 0]]);
    assert!(!cat.is_monomorphism(&m).unwrap());
    assert_eq!(
        rewriting::gluing_conditions(&cat, delete_edge.left(), &m),
        Ok(None)
    );
    let r = rewriting::rewrite_match(&cat, delete_edge, &m).unwrap();
    assert_eq!(r.result.sizes(), &[0, 1]);
    assert!(is_pushout(
        &cat,
        delete_edge.left(),
        &m,
        &r.interface_into_context,
        &r.context_into_target
    ));

    // The boundary of identification: two deleted parallel edges onto one
    // edge, and a deleted edge identified with a kept one.
    let edge = graph(&c, 2, &[(0, 1)]);
    let delete_two = &rules[4].1;
    let m = map(delete_two.pattern(), &edge, vec![vec![0, 0], vec![0, 1]]);
    assert_eq!(
        rewriting::gluing_conditions(&cat, delete_two.left(), &m),
        Ok(Some(
            "identification: the match identifies an element the rule deletes"
        ))
    );
    let delete_one = &rules[5].1;
    let m = map(delete_one.pattern(), &edge, vec![vec![0, 0], vec![0, 1]]);
    assert_eq!(
        rewriting::gluing_conditions(&cat, delete_one.left(), &m),
        Ok(Some(
            "identification: the match identifies an element the rule deletes"
        ))
    );

    // Deleting the middle of a path `a → b → c` (the vertex `b` and both
    // edges). In `0 → 1 → 2 → 3` with `1 → 3`, the match `0 → 1 → 2`
    // dangles (`1 → 3` would lose its source), `1 → 2 → 3` does not; the
    // result is `0 → 1 → 3`.
    let g = graph(&c, 4, &[(0, 1), (1, 2), (2, 3), (1, 3)]);
    let middle = &rules[6].1;
    let found = rewriting::matches(&cat, middle, &g, LIMIT).unwrap();
    assert_eq!(found.len(), 1);
    assert_eq!(found[0].components()[1], vec![1, 2, 3]);
    let (_, r) = rewriting::rewrite(&cat, middle, &g).unwrap().unwrap();
    let path = graph(&c, 3, &[(0, 1), (1, 2)]);
    assert!(
        homsearch::isomorphism(&cat, &r.result, &path)
            .unwrap()
            .is_some()
    );
}

/// Regression: fa69d4b indexed the components of natural maps of another
/// category by the objects of `c`. With fewer objects than `c` it panicked
/// (index out of bounds) in `Rule::new`, `gluing_conditions` and the
/// monomorphism tests; with more, the tests read only the first components
/// and answered wrongly.
#[test]
fn rewriting_rejects_another_category() {
    let (g, one) = (graphs(), point());
    let graphs = Copresheaves::new(Arc::clone(&g));
    let sets = Copresheaves::new(Arc::clone(&one));
    let (a, b) = (set(&one, 1), set(&one, 2));
    let l = map(&a, &b, vec![vec![0]]);
    let r = sets.identity_morphism(&a);
    assert_eq!(
        Rule::new(&graphs, l.clone(), r.clone()).unwrap_err(),
        Error::CategoryMismatch
    );
    let m = sets.identity_morphism(&b);
    assert_eq!(
        rewriting::gluing_conditions(&graphs, &l, &m).unwrap_err(),
        Error::CategoryMismatch
    );
    assert_eq!(
        rewriting::pushout_complement(&graphs, &l, &m).unwrap_err(),
        Error::CategoryMismatch
    );
    assert_eq!(
        graphs.is_monomorphism(&l).unwrap_err(),
        Error::CategoryMismatch
    );
    assert_eq!(
        graphs.is_epimorphism(&l).unwrap_err(),
        Error::CategoryMismatch
    );
    assert_eq!(
        graphs.is_isomorphism(&l).unwrap_err(),
        Error::CategoryMismatch
    );
    assert_eq!(graphs.inverse(&m).unwrap_err(), Error::CategoryMismatch);
    // Over the chain `0 → 1 → 2` (three objects): a natural map that is not
    // injective at `2` only, which fa69d4b called a monomorphism of graphs.
    let c3 = chain(3);
    let cset = |sizes: Vec<usize>| -> CSet {
        let maps = (0..c3.morphism_count() as u32)
            .map(|f| match (c3.dom(f) as usize, c3.cod(f) as usize) {
                (a, b) if a == b => (0..sizes[a] as u32).collect(),
                (a, _) => vec![0; sizes[a]],
            })
            .collect();
        Arc::new(Copresheaf::new(Arc::clone(&c3), sizes, maps).unwrap())
    };
    let f = map(
        &cset(vec![1, 1, 2]),
        &cset(vec![1, 1, 1]),
        vec![vec![0], vec![0], vec![0, 0]],
    );
    assert!(
        !Copresheaves::new(Arc::clone(&c3))
            .is_monomorphism(&f)
            .unwrap()
    );
    assert_eq!(
        graphs.is_monomorphism(&f).unwrap_err(),
        Error::CategoryMismatch
    );
    // A rule of the sets used on graphs, and a graph given to a rule of
    // sets.
    let rule = Rule::new(&sets, l, r).unwrap();
    let dot = graph(&g, 1, &[]);
    assert_eq!(
        rewriting::matches(&graphs, &rule, &dot, LIMIT).unwrap_err(),
        Error::CategoryMismatch
    );
    assert_eq!(
        rewriting::matches(&sets, &rule, &dot, LIMIT).unwrap_err(),
        Error::CategoryMismatch
    );
    assert!(matches!(
        rewriting::rewrite_match(&graphs, &rule, &m),
        Err(Error::CategoryMismatch)
    ));
}

// ---------------------------------------------------------------------
// Exponentials.

/// fa69d4b's exponential, evaluation and transpose (along the standard
/// product), written on the public API.
struct OldExponential {
    object: Copresheaf,
    lists: Vec<Vec<NaturalMap>>,
    index: Vec<HashMap<Components, u32>>,
    numbers: Vec<Vec<u32>>,
}

fn old_exponential(cat: &Copresheaves, a: &CSet, b: &CSet) -> Result<OldExponential, Error> {
    let category = Arc::clone(cat.category());
    let objects = category.object_count();
    let (mut products, mut representables, mut numbers, mut lists, mut index) =
        (Vec::new(), Vec::new(), Vec::new(), Vec::new(), Vec::new());
    for c in 0..objects as u32 {
        let mut number = vec![u32::MAX; category.morphism_count()];
        let mut counts = vec![0u32; objects];
        for &g in category.leaving(c) {
            let e = category.cod(g) as usize;
            number[g as usize] = counts[e];
            counts[e] += 1;
        }
        let y: CSet = Arc::new(Copresheaf::representable(Arc::clone(&category), c));
        let product = cat.direct_product(&[Arc::clone(&y), Arc::clone(a)])?;
        let list = cat.morphisms(&product.vertex, b, cat.hom_limit())?;
        index.push(
            list.iter()
                .enumerate()
                .map(|(i, phi)| (phi.components().to_vec(), i as u32))
                .collect::<HashMap<_, _>>(),
        );
        lists.push(list);
        products.push(product);
        representables.push(y);
        numbers.push(number);
    }
    let generators = category.generating_set().to_vec();
    let mut generator_maps = Vec::new();
    for &f in &generators {
        let (c, d) = (category.dom(f) as usize, category.cod(f) as usize);
        let components = (0..objects)
            .map(|e| {
                category
                    .leaving(d as u32)
                    .iter()
                    .filter(|&&g| category.cod(g) as usize == e)
                    .map(|&g| numbers[c][category.then(f, g).unwrap() as usize])
                    .collect()
            })
            .collect();
        let yf = NaturalMap::new(
            Arc::clone(&representables[d]),
            Arc::clone(&representables[c]),
            components,
        )?;
        let shift = cat.direct_product_on_morphisms(
            &products[d],
            &[yf, cat.identity_morphism(a)],
            &products[c],
        )?;
        let images = lists[c]
            .iter()
            .map(|phi| index[d][cat.pre_compose(&shift, phi).unwrap().components()])
            .collect();
        generator_maps.push(images);
    }
    let sizes = lists.iter().map(Vec::len).collect();
    let object = Copresheaf::extend(category, sizes, &generators, generator_maps)?;
    Ok(OldExponential {
        object,
        lists,
        index,
        numbers,
    })
}

fn old_evaluation(cat: &Copresheaves, old: &OldExponential, a: &CSet) -> Components {
    let category = cat.category();
    (0..category.object_count())
        .map(|c| {
            let size = a.size(c as u32);
            let id = old.numbers[c][category.identity(c as u32) as usize];
            old.lists[c]
                .iter()
                .flat_map(|phi| (0..size).map(move |x| phi.components()[c][id as usize * size + x]))
                .collect()
        })
        .collect()
}

fn old_lambda(
    cat: &Copresheaves,
    old: &OldExponential,
    x: &CSet,
    a: &CSet,
    f: &NaturalMap,
) -> Components {
    let category = cat.category();
    let objects = category.object_count() as u32;
    (0..objects)
        .map(|c| {
            (0..x.size(c) as u32)
                .map(|z| {
                    let psi: Components = (0..objects)
                        .map(|e| {
                            let size = a.size(e);
                            category
                                .leaving(c)
                                .iter()
                                .filter(|&&g| category.cod(g) == e)
                                .flat_map(|&g| {
                                    let moved = x.map(g)[z as usize] as usize;
                                    (0..size)
                                        .map(move |w| f.components()[e as usize][moved * size + w])
                                })
                                .collect()
                        })
                        .collect();
                    old.index[c as usize][&psi]
                })
                .collect()
        })
        .collect()
}

#[test]
fn exponentials_agree_with_fa69d4b() {
    let mut rng = Rng(23);
    let mut compared = 0;
    for (name, c) in schemas() {
        let xs = samples(&c, &mut rng, 5, 3);
        for a in &xs {
            for b in &xs {
                // A fresh category (an empty cache) and a shared one.
                let fresh = Copresheaves::new(Arc::clone(&c));
                let old = match old_exponential(&fresh, a, b) {
                    Err(Error::LimitExceeded { .. }) => {
                        assert_eq!(
                            fresh.exponential(a, b).unwrap_err(),
                            Error::LimitExceeded { limit: LIMIT }
                        );
                        continue;
                    }
                    old => old.unwrap(),
                };
                compared += 1;
                let exp = fresh.exponential(a, b).unwrap();
                assert_eq!(*exp, old.object, "{name}: B^A");
                let ev = fresh.evaluation(a, b).unwrap();
                assert_eq!(
                    ev.components(),
                    &old_evaluation(&fresh, &old, a)[..],
                    "{name}: ev"
                );
                for x in &xs {
                    let product = fresh
                        .direct_product(&[Arc::clone(x), Arc::clone(a)])
                        .unwrap();
                    let fs = fresh.morphisms(&product.vertex, b, LIMIT).unwrap();
                    for f in fs.iter().step_by(fs.len() / 5 + 1) {
                        let lambda = fresh.cartesian_lambda(&product, b, f).unwrap();
                        assert_eq!(lambda.components(), &old_lambda(&fresh, &old, x, a, f)[..]);
                    }
                }
                // Cold and warm calls agree.
                let cold = Copresheaves::new(Arc::clone(&c));
                assert_eq!(
                    cold.evaluation(a, b).unwrap(),
                    fresh.evaluation(a, b).unwrap()
                );
            }
        }
    }
    assert!(compared > 100, "{compared}");
}

/// `(g × id) ; ev`, with `g × id` the pairing of `p ; g` and `q` into the
/// product `ranges` of `[B^A, A]`, for the product `(P, [p, q])`.
fn uncurry(
    cat: &Copresheaves,
    product: &Cone<CSet, NaturalMap>,
    a: &CSet,
    b: &CSet,
    g: &NaturalMap,
) -> NaturalMap {
    let exp = cat.exponential(a, b).unwrap();
    let ranges = cat.direct_product(&[exp, Arc::clone(a)]).unwrap();
    let pair = cat
        .universal_morphism_into_direct_product(
            &ranges,
            &product.vertex,
            &[
                cat.pre_compose(&product.legs[0], g).unwrap(),
                product.legs[1].clone(),
            ],
        )
        .unwrap();
    cat.pre_compose(&pair, &cat.evaluation(a, b).unwrap())
        .unwrap()
}

#[test]
fn transposition_is_a_bijection() {
    let mut rng = Rng(29);
    for (name, c) in [
        ("reflexive graphs", reflexive_graphs()),
        ("Z/4", cyclic(4)),
        ("T_2", t2()),
        ("chain", chain(3)),
    ] {
        let cat = Copresheaves::new(Arc::clone(&c));
        let small = samples(&c, &mut rng, 3, 2);
        let xs = samples(&c, &mut rng, 4, 3);
        for x in &small {
            for a in &small {
                for b in &xs {
                    let product = cat.direct_product(&[Arc::clone(x), Arc::clone(a)]).unwrap();
                    let fs = cat.morphisms(&product.vertex, b, LIMIT).unwrap();
                    let exp = match cat.exponential(a, b) {
                        Err(Error::LimitExceeded { .. }) => continue,
                        exp => exp.unwrap(),
                    };
                    let gs = components_of(&cat.morphisms(x, &exp, LIMIT).unwrap());
                    assert_eq!(
                        fs.len(),
                        gs.len(),
                        "{name}: |Hom(X × A, B)| = |Hom(X, B^A)|"
                    );
                    let mut images = HashSet::new();
                    for f in &fs {
                        let g = cat.cartesian_lambda(&product, b, f).unwrap();
                        assert_eq!(
                            uncurry(&cat, &product, a, b, &g),
                            *f,
                            "{name}: (λf × id) ; ev = f"
                        );
                        assert!(
                            images.insert(g.components().to_vec()),
                            "{name}: λ is injective"
                        );
                    }
                    for g in &gs {
                        assert!(images.contains(g), "{name}: λ is onto");
                    }
                }
            }
        }
    }
}

#[test]
fn exponential_sizes_by_brute_force() {
    let mut rng = Rng(31);
    let mut counted = 0;
    for (name, c) in schemas() {
        let cat = Copresheaves::new(Arc::clone(&c));
        let xs = samples(&c, &mut rng, 4, 3);
        for a in &xs {
            for b in &xs {
                let Ok(exp) = cat.exponential(a, b) else {
                    continue;
                };
                for e in 0..c.object_count() as u32 {
                    let y: CSet = Arc::new(Copresheaf::representable(Arc::clone(&c), e));
                    let ya = cat.direct_product(&[y, Arc::clone(a)]).unwrap().vertex;
                    // At most `3^9` maps to try.
                    if total(&ya) <= 9 {
                        counted += 1;
                        assert_eq!(exp.size(e), brute_force_natural(&ya, b).len(), "{name}");
                    }
                }
            }
        }
    }
    assert!(counted > 100, "{counted}");
}

/// For `Z/n`-sets, `B^A` is the set of all maps `A → B` with `k` acting by
/// `φ ↦ B(k) ∘ φ ∘ A(k)⁻¹` (`Z/n` is abelian, so the order of the factors
/// does not matter).
#[test]
fn exponentials_of_z_sets_are_conjugation() {
    for n in [2u32, 3, 4] {
        let c = cyclic(n);
        let cat = Copresheaves::new(Arc::clone(&c));
        let perms: Vec<Vec<u32>> = vec![
            vec![0],
            vec![1, 0],
            vec![1, 2, 0],
            vec![1, 0, 2],
            vec![0, 1],
        ];
        let ok = |p: &Vec<u32>| {
            let mut x: Vec<u32> = (0..p.len() as u32).collect();
            for _ in 0..n {
                x = x.iter().map(|&i| p[i as usize]).collect();
            }
            x.iter().enumerate().all(|(i, &v)| v == i as u32)
        };
        let sets: Vec<CSet> = perms
            .iter()
            .filter(|p| ok(p))
            .map(|p| z_set(&c, p))
            .collect();
        for a in &sets {
            for b in &sets {
                let (m, k) = (a.size(0), b.size(0));
                let count = (k as u32).pow(m as u32) as usize;
                let decode = |code: usize| -> Vec<u32> {
                    let mut out = vec![0u32; m];
                    let mut code = code;
                    for slot in out.iter_mut().rev() {
                        *slot = (code % k) as u32;
                        code /= k;
                    }
                    out
                };
                let encode = |phi: &[u32]| phi.iter().fold(0usize, |acc, &v| acc * k + v as usize);
                let inverse = |p: &[u32]| {
                    let mut inv = vec![0u32; p.len()];
                    for (i, &v) in p.iter().enumerate() {
                        inv[v as usize] = i as u32;
                    }
                    inv
                };
                let maps = (0..n)
                    .map(|g| {
                        let (pa, pb) = (inverse(a.map(g)), b.map(g));
                        (0..count)
                            .map(|code| {
                                let phi = decode(code);
                                let moved: Vec<u32> =
                                    (0..m).map(|x| pb[phi[pa[x] as usize] as usize]).collect();
                                encode(&moved) as u32
                            })
                            .collect()
                    })
                    .collect();
                let conjugation: CSet =
                    Arc::new(Copresheaf::new(Arc::clone(&c), vec![count], maps).unwrap());
                let exp = cat.exponential(a, b).unwrap();
                assert!(
                    homsearch::isomorphism(&cat, &exp, &conjugation)
                        .unwrap()
                        .is_some()
                );
            }
        }
        check::closed_monoidal_axioms(
            &CartesianMonoidal(cat.clone()),
            &sets[..3.min(sets.len())],
            LIMIT,
        )
        .unwrap();
    }
}

/// Regression: fa69d4b read the elements of `X × A` by the standard
/// numbering, whatever product cone it was given, so along the product
/// with its vertex permuted it returned a morphism that is not the
/// transpose.
#[test]
fn transpose_along_another_product_cone() {
    let g = graphs();
    let cat = Copresheaves::new(Arc::clone(&g));
    let (x, a, b) = (graph(&g, 2, &[]), graph(&g, 2, &[]), graph(&g, 2, &[]));
    let product = cat
        .direct_product(&[Arc::clone(&x), Arc::clone(&a)])
        .unwrap();
    let sigma = map(
        &product.vertex,
        &product.vertex,
        vec![vec![], vec![1, 0, 2, 3]],
    );
    let legs: Vec<NaturalMap> = product
        .legs
        .iter()
        .map(|leg| cat.pre_compose(&sigma, leg).unwrap())
        .collect();
    let other = Cone {
        vertex: Arc::clone(&product.vertex),
        legs,
    };
    // `f` is the second projection of the other cone.
    let f = map(
        &product.vertex,
        &b,
        vec![vec![], other.legs[1].components()[1].clone()],
    );
    let lambda = cat.cartesian_lambda(&other, &b, &f).unwrap();
    assert_eq!(uncurry(&cat, &other, &a, &b, &lambda), f);
    // Both points go to the identity map `A → B`, as along the standard
    // product.
    let standard = map(
        &product.vertex,
        &b,
        vec![vec![], product.legs[1].components()[1].clone()],
    );
    assert_eq!(
        lambda,
        cat.cartesian_lambda(&product, &b, &standard).unwrap()
    );
    // Legs that do not pair the vertex bijectively with `X × A`.
    let collapse = map(
        &product.vertex,
        &product.vertex,
        vec![vec![], vec![0, 0, 2, 3]],
    );
    let legs = product
        .legs
        .iter()
        .map(|leg| cat.pre_compose(&collapse, leg).unwrap())
        .collect();
    let not_a_product = Cone {
        vertex: Arc::clone(&product.vertex),
        legs,
    };
    assert_eq!(
        cat.cartesian_lambda(&not_a_product, &b, &f).unwrap_err(),
        Error::NotWellDefined("product cone")
    );
}

#[test]
fn exponential_limits() {
    let g = graphs();
    let cat = Copresheaves::new(Arc::clone(&g)).with_limit(8);
    let (a, b) = (graph(&g, 2, &[]), graph(&g, 3, &[]));
    // `B^A(V)` has `3^2 = 9` elements, more than 8.
    assert_eq!(
        cat.exponential(&a, &b).unwrap_err(),
        Error::LimitExceeded { limit: 8 }
    );
    assert_eq!(
        cat.evaluation(&a, &b).unwrap_err(),
        Error::LimitExceeded { limit: 8 }
    );
    // The cache does not outlive a change of limit.
    let wide = Copresheaves::new(Arc::clone(&g));
    assert_eq!(wide.exponential(&a, &b).unwrap().size(1), 9);
    let narrow = wide.clone().with_limit(8);
    assert_eq!(
        narrow.exponential(&a, &b).unwrap_err(),
        Error::LimitExceeded { limit: 8 }
    );
    assert_eq!(wide.exponential(&a, &b).unwrap().size(1), 9);
    // Another category's C-sets.
    let one = point();
    assert_eq!(
        cat.exponential(&set(&one, 1), &b).unwrap_err(),
        Error::CategoryMismatch
    );
}

// ---------------------------------------------------------------------
// Data migration.

/// The functor between discrete categories with the given object map.
fn discrete_functor(n: usize, m: usize, objects: Vec<u32>) -> FinFunctor {
    let (c, d) = (discrete(n), discrete(m));
    let morphisms = (0..c.morphism_count() as u32)
        .map(|f| d.identity(objects[c.dom(f) as usize]))
        .collect();
    FinFunctor::new(c, d, objects, morphisms).unwrap()
}

/// `B(Z/n) → B(Z/m)`, `k ↦ k mod m` (`m` divides `n`).
fn reduction(n: u32, m: u32) -> FinFunctor {
    FinFunctor::new(
        cyclic(n),
        cyclic(m),
        vec![0],
        (0..n).map(|k| k % m).collect(),
    )
    .unwrap()
}

fn orbits_and_fixed(x: &CSet, elements: &[u32]) -> (usize, usize) {
    // Orbits of the subgroup generated by `elements`, by union-find.
    let n = x.size(0);
    let mut parent: Vec<usize> = (0..n).collect();
    fn find(parent: &mut [usize], mut i: usize) -> usize {
        while parent[i] != i {
            i = parent[i];
        }
        i
    }
    for &g in elements {
        for i in 0..n {
            let (a, b) = (
                find(&mut parent, i),
                find(&mut parent, x.map(g)[i] as usize),
            );
            parent[a] = b;
        }
    }
    let orbits = (0..n).filter(|&i| find(&mut parent, i) == i).count();
    let fixed = (0..n)
        .filter(|&i| elements.iter().all(|&g| x.map(g)[i] as usize == i))
        .count();
    (orbits, fixed)
}

#[test]
fn sigma_and_pi_against_independent_counts() {
    // Discrete categories: sums and products, and the empty sum and
    // product off the image.
    let f = discrete_functor(3, 3, vec![0, 0, 1]);
    let sigma = LeftPushforward::new(f.clone());
    let pi = RightPushforward::new(f.clone(), LIMIT);
    for sizes in [[0usize, 0, 0], [2, 3, 1], [1, 0, 4], [3, 3, 3]] {
        let c = f.source();
        let maps = (0..c.morphism_count() as u32)
            .map(|g| (0..sizes[c.dom(g) as usize] as u32).collect())
            .collect();
        let x: CSet = Arc::new(Copresheaf::new(Arc::clone(c), sizes.to_vec(), maps).unwrap());
        let s = sigma.apply_object(&x).unwrap();
        assert_eq!(s.sizes(), &[sizes[0] + sizes[1], sizes[2], 0]);
        let p = pi.apply_object(&x).unwrap();
        assert_eq!(p.sizes(), &[sizes[0] * sizes[1], sizes[2], 1]);
    }
    // `Z/n`-sets: along `Z/4 → 1`, orbits and fixed points; along `1 →
    // Z/3`, induction (`3 |S|`) and coinduction (`|S|^3`); along `Z/4 →
    // Z/2`, the orbits and fixed points of the kernel `{0, 2}`.
    let z4 = cyclic(4);
    let bang = FinFunctor::new(Arc::clone(&z4), point(), vec![0], vec![0; 4]).unwrap();
    let mod2 = reduction(4, 2);
    let perms: [&[u32]; 5] = [
        &[0],
        &[1, 0],
        &[1, 2, 3, 0],
        &[1, 0, 3, 2, 4, 5],
        &[1, 2, 3, 0, 5, 4, 6],
    ];
    for p in perms {
        let x = z_set(&z4, p);
        let (orbits, fixed) = orbits_and_fixed(&x, &[1]);
        assert_eq!(
            LeftPushforward::new(bang.clone())
                .apply_object(&x)
                .unwrap()
                .size(0),
            orbits
        );
        assert_eq!(
            RightPushforward::new(bang.clone(), LIMIT)
                .apply_object(&x)
                .unwrap()
                .size(0),
            fixed
        );
        let (orbits, fixed) = orbits_and_fixed(&x, &[2]);
        assert_eq!(
            LeftPushforward::new(mod2.clone())
                .apply_object(&x)
                .unwrap()
                .size(0),
            orbits
        );
        assert_eq!(
            RightPushforward::new(mod2.clone(), LIMIT)
                .apply_object(&x)
                .unwrap()
                .size(0),
            fixed
        );
    }
    let z3 = cyclic(3);
    let include = FinFunctor::new(point(), Arc::clone(&z3), vec![0], vec![0]).unwrap();
    for n in 0..4usize {
        let s = set(include.source(), n);
        assert_eq!(
            LeftPushforward::new(include.clone())
                .apply_object(&s)
                .unwrap()
                .size(0),
            3 * n
        );
        assert_eq!(
            RightPushforward::new(include.clone(), LIMIT)
                .apply_object(&s)
                .unwrap()
                .size(0),
            n.pow(3)
        );
    }
    // The limit, and another category's C-sets.
    let s = set(include.source(), 3);
    assert_eq!(
        RightPushforward::new(include.clone(), 26)
            .apply_object(&s)
            .unwrap_err(),
        Error::LimitExceeded { limit: 26 }
    );
    let wrong = z_set(&z3, &[0]);
    assert_eq!(
        LeftPushforward::new(include.clone())
            .apply_object(&wrong)
            .unwrap_err(),
        Error::CategoryMismatch
    );
    assert_eq!(
        SigmaUnit::new(include.clone())
            .unwrap()
            .component(&wrong)
            .unwrap_err(),
        Error::CategoryMismatch
    );
    assert_eq!(
        PiCounit::new(include, LIMIT)
            .unwrap()
            .component(&wrong)
            .unwrap_err(),
        Error::CategoryMismatch
    );
}

/// The functors to migrate along, with sample `C`-sets and `D`-sets.
fn migrations(rng: &mut Rng) -> Vec<(&'static str, FinFunctor, Vec<CSet>, Vec<CSet>)> {
    let g = graphs();
    let r = reflexive_graphs();
    let vertex = FinFunctor::new(point(), Arc::clone(&g), vec![1], vec![1]).unwrap();
    let bang = FinFunctor::new(Arc::clone(&g), point(), vec![0, 0], vec![0; 4]).unwrap();
    // Graphs into reflexive graphs (forget that the loops are special).
    let forget =
        FinFunctor::new(Arc::clone(&g), Arc::clone(&r), vec![0, 1], vec![0, 1, 2, 3]).unwrap();
    let mod2 = reduction(4, 2);
    let chain_end = FinFunctor::new(chain(2), chain(3), vec![0, 2], {
        // `0 ≤ 0`, `0 ≤ 1`, `1 ≤ 1` to `0 ≤ 0`, `0 ≤ 2`, `2 ≤ 2`.
        let (c, d) = (chain(2), chain(3));
        (0..c.morphism_count() as u32)
            .map(|f| {
                let (a, b) = ([0, 2][c.dom(f) as usize], [0, 2][c.cod(f) as usize]);
                *d.leaving(a).iter().find(|&&h| d.cod(h) == b).unwrap()
            })
            .collect()
    })
    .unwrap();
    let mut out = Vec::new();
    for (name, f) in [
        ("V", vertex),
        ("!", bang),
        ("forget", forget),
        ("mod 2", mod2),
        ("chain", chain_end),
    ] {
        let xs = samples(f.source(), rng, 3, 4);
        let ys = samples(f.target(), rng, 3, 4);
        out.push((name, f, xs, ys));
    }
    out
}

#[test]
fn migration_is_given_by_the_universal_properties() {
    let mut rng = Rng(37);
    for (name, f, xs, ys) in migrations(&mut rng) {
        let (cs, ds) = (
            Copresheaves::new(Arc::clone(f.source())),
            Copresheaves::new(Arc::clone(f.target())),
        );
        let sigma = LeftPushforward::new(f.clone());
        let pi = RightPushforward::new(f.clone(), LIMIT);
        let delta = caylex_cap::functor::instances::Restriction::new(f.clone());
        let (su, sc) = (
            SigmaUnit::new(f.clone()).unwrap(),
            SigmaCounit::new(f.clone()).unwrap(),
        );
        let (pu, pc) = (
            PiUnit::new(f.clone(), LIMIT).unwrap(),
            PiCounit::new(f.clone(), LIMIT).unwrap(),
        );
        check::functor_axioms(&sigma, &xs, LIMIT).unwrap();
        check::functor_axioms(&pi, &xs, LIMIT).unwrap();
        check::naturality(&su, &xs, LIMIT).unwrap();
        check::naturality(&sc, &ys, LIMIT).unwrap();
        check::naturality(&pu, &ys, LIMIT).unwrap();
        check::naturality(&pc, &xs, LIMIT).unwrap();
        // `Σ α` and `Π α` are the unique maps of the universal properties.
        for x in &xs {
            for x2 in &xs {
                let (eta, eta2) = (su.component(x).unwrap(), su.component(x2).unwrap());
                let (eps, eps2) = (pc.component(x).unwrap(), pc.component(x2).unwrap());
                let (sx, sx2) = (
                    sigma.apply_object(x).unwrap(),
                    sigma.apply_object(x2).unwrap(),
                );
                let (px, px2) = (pi.apply_object(x).unwrap(), pi.apply_object(x2).unwrap());
                for alpha in cs.morphisms(x, x2, LIMIT).unwrap() {
                    let right = cs.pre_compose(&alpha, &eta2).unwrap();
                    let fits: Vec<_> = ds
                        .morphisms(&sx, &sx2, LIMIT)
                        .unwrap()
                        .into_iter()
                        .filter(|u| {
                            cs.pre_compose(&eta, &delta.apply_morphism(u).unwrap())
                                .unwrap()
                                == right
                        })
                        .collect();
                    assert_eq!(
                        fits,
                        vec![sigma.apply_morphism(&alpha).unwrap()],
                        "{name}: Σ α"
                    );
                    let right = cs.pre_compose(&eps, &alpha).unwrap();
                    let fits: Vec<_> = ds
                        .morphisms(&px, &px2, LIMIT)
                        .unwrap()
                        .into_iter()
                        .filter(|u| {
                            cs.pre_compose(&delta.apply_morphism(u).unwrap(), &eps2)
                                .unwrap()
                                == right
                        })
                        .collect();
                    assert_eq!(
                        fits,
                        vec![pi.apply_morphism(&alpha).unwrap()],
                        "{name}: Π α"
                    );
                }
            }
        }
        // The counit of `Σ ⊣ Δ` and the unit of `Δ ⊣ Π` likewise.
        for y in &ys {
            let dy = delta.apply_object(y).unwrap();
            let id = cs.identity_morphism(&dy);
            let eta = su.component(&dy).unwrap();
            let sdy = sigma.apply_object(&dy).unwrap();
            let fits: Vec<_> = ds
                .morphisms(&sdy, y, LIMIT)
                .unwrap()
                .into_iter()
                .filter(|u| {
                    cs.pre_compose(&eta, &delta.apply_morphism(u).unwrap())
                        .unwrap()
                        == id
                })
                .collect();
            assert_eq!(fits, vec![sc.component(y).unwrap()], "{name}: ε of Σ ⊣ Δ");
            let eps = pc.component(&dy).unwrap();
            let pdy = pi.apply_object(&dy).unwrap();
            let fits: Vec<_> = ds
                .morphisms(y, &pdy, LIMIT)
                .unwrap()
                .into_iter()
                .filter(|u| {
                    cs.pre_compose(&delta.apply_morphism(u).unwrap(), &eps)
                        .unwrap()
                        == id
                })
                .collect();
            assert_eq!(fits, vec![pu.component(y).unwrap()], "{name}: η of Δ ⊣ Π");
        }
    }
}

#[test]
fn migration_agrees_with_fa69d4b() {
    // fa69d4b computed the unit of `Σ ⊣ Δ` and the counit of `Δ ⊣ Π` with a
    // second Kan extension, and the actions of an endomorphism with two:
    // the same values, from `left_kan` and `right_kan` directly.
    let mut rng = Rng(41);
    for (name, f, xs, _) in migrations(&mut rng) {
        let (su, pc) = (
            SigmaUnit::new(f.clone()).unwrap(),
            PiCounit::new(f.clone(), LIMIT).unwrap(),
        );
        let cs = Copresheaves::new(Arc::clone(f.source()));
        for x in &xs {
            let (s, unit) = x.left_kan(&f).unwrap();
            let eta = su.component(x).unwrap();
            assert_eq!(eta.components(), &unit[..], "{name}");
            assert_eq!(**eta.range(), s.pullback(&f).unwrap());
            let (p, counit) = x.right_kan(&f, LIMIT).unwrap();
            let eps = pc.component(x).unwrap();
            assert_eq!(eps.components(), &counit[..], "{name}");
            assert_eq!(**eps.source(), p.pullback(&f).unwrap());
            // An endomorphism (one Kan extension for both ends) and the
            // same map between equal but distinct `Arc`s.
            let copy: CSet = Arc::new((**x).clone());
            for alpha in cs.morphisms(x, x, LIMIT).unwrap().into_iter().take(8) {
                let twin = map(x, &copy, alpha.components().to_vec());
                let sigma = LeftPushforward::new(f.clone());
                let (a, b) = (
                    sigma.apply_morphism(&alpha).unwrap(),
                    sigma.apply_morphism(&twin).unwrap(),
                );
                assert_eq!(a.components(), b.components(), "{name}");
                let pi = RightPushforward::new(f.clone(), LIMIT);
                let (a, b) = (
                    pi.apply_morphism(&alpha).unwrap(),
                    pi.apply_morphism(&twin).unwrap(),
                );
                assert_eq!(a.components(), b.components(), "{name}");
            }
        }
    }
}
