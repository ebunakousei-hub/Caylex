//! Finite categories given by their composition tables, checked on
//! construction.
//!
//! Composition is written in diagrammatic order: `f ; g` is `f` followed by
//! `g` (it is `g ∘ f`), defined exactly when `cod f = dom g`, as for paths
//! in `caylex-cset`.
//!
//! **Storage.** Only composable pairs are stored. Morphism `f` owns one row
//! of the table, indexed like `leaving(cod f)`, so `f ; g` is
//! `table[row[f] + slot[g]]`, where `slot[g]` is the position of `g` in
//! `leaving(dom g)`. The table has exactly `P = Σ_c |in(c)| · |out(c)|`
//! entries (the composable pairs), against `m²` for a square table: for a
//! chain of `n` objects `P ≈ n³/6` while `m² ≈ n⁴/4`.
//!
//! **Associativity.** Checked by Light's test on a generating set `S`
//! (see [`ValidatedFinCat::generating_set`]): it suffices that
//! `(f ; s) ; h = f ; (s ; h)` for every `s ∈ S` and all composable `f`,
//! `h`. Proof: let `A` be the set of morphisms `a` with
//! `(f ; a) ; h = f ; (a ; h)` for all composable `f`, `h`. Identities lie
//! in `A` by the identity laws, and `S ⊆ A` by the test. If `a, b ∈ A` and
//! `cod a = dom b`, then for composable `f`, `h`:
//! `(f;(a;b));h = ((f;a);b);h = (f;a);(b;h) = f;(a;(b;h)) = f;((a;b);h)`,
//! using `a ∈ A` (with `h := b`), `b ∈ A` (with `f := f;a`), `a ∈ A` (with
//! `h := b;h`) and `b ∈ A` (with `f := a`). So `A` is closed under
//! composition, contains `S` and the identities, hence every morphism.
//! The cost is `Σ_{s∈S} |in(dom s)| · |out(cod s)|` instead of the number
//! of composable triples; for a group of order `n`, `|S| ≤ log₂ n` and the
//! cost is `n² log₂ n` instead of `n³`.
use crate::error::{Error, Result};
use caylex_core::resources::checkpoint;

/// Up to this many morphisms, [`ValidatedFinCat::new`] checks associativity
/// on all `m³` entries of the square table before building anything.
const SMALL_TABLE: usize = 16;

/// The raw tables of a finite category with `objects` objects and
/// `m = dom.len()` morphisms: `dom[f]`, `cod[f]`, `identity[c]`, and
/// `compose[f * m + g] = Some(f ; g)` when `cod f = dom g` (`None`
/// otherwise). This square layout is the simplest input; for large
/// categories, [`ValidatedFinCat::from_fn`] avoids the `m²` table.
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct FinCatData {
    pub objects: usize,
    pub dom: Vec<u32>,
    pub cod: Vec<u32>,
    pub identity: Vec<u32>,
    pub compose: Vec<Option<u32>>,
}

/// A finite category whose tables satisfy the axioms: endpoints, identity
/// laws and associativity. It can only be obtained from the checking
/// constructors ([`ValidatedFinCat::new`], [`ValidatedFinCat::from_fn`] and
/// the constructions built on them).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct ValidatedFinCat {
    objects: usize,
    dom: Vec<u32>,
    cod: Vec<u32>,
    identity: Vec<u32>,
    /// `leaving(c)` is `lists[starts[c]..starts[c + 1]]` and `arriving(c)`
    /// is `lists[starts[o + 1 + c]..starts[o + 2 + c]]`, both increasing.
    starts: Vec<usize>,
    lists: Vec<u32>,
    /// Position of each morphism in `leaving(dom f)`.
    slot: Vec<u32>,
    /// Start of the row of each morphism in `table`.
    row: Vec<usize>,
    table: Vec<u32>,
    /// [`ValidatedFinCat::generating_set`], in the order chosen, and the
    /// same set by domain: `generators_leaving(c)` is
    /// `by_domain[by_domain_starts[c]..by_domain_starts[c + 1]]`.
    generators: Vec<u32>,
    by_domain: Vec<u32>,
    by_domain_starts: Vec<usize>,
}

/// The shape of a category before its composites are known: endpoints,
/// identities and adjacency, with the ranges already checked.
struct Shape {
    objects: usize,
    dom: Vec<u32>,
    cod: Vec<u32>,
    identity: Vec<u32>,
}

impl Shape {
    fn new(objects: usize, dom: Vec<u32>, cod: Vec<u32>, identity: Vec<u32>) -> Result<Self> {
        let m = dom.len();
        length("cod", m, cod.len())?;
        length("identity", objects, identity.len())?;
        if m > u32::MAX as usize || objects > u32::MAX as usize {
            return Err(Error::TooLarge(m.max(objects)));
        }
        range("dom", &dom, objects)?;
        range("cod", &cod, objects)?;
        range("identity", &identity, m)?;
        for (c, &id) in identity.iter().enumerate() {
            if dom[id as usize] != c as u32 || cod[id as usize] != c as u32 {
                return Err(Error::NotAnIdentity { object: c as u32 });
            }
        }
        Ok(Self {
            objects,
            dom,
            cod,
            identity,
        })
    }

    /// [`Self::build_rows`] with the composites given pair by pair.
    fn build(self, mut compose: impl FnMut(u32, u32) -> Result<u32>) -> Result<ValidatedFinCat> {
        self.build_rows(|f, leaving, row| {
            for (out, &g) in row.iter_mut().zip(leaving) {
                *out = compose(f, g)?;
            }
            Ok(())
        })
    }

    /// Builds the adjacency and fills the table row by row: `fill(f,
    /// leaving, row)` writes `f ; leaving[i]` into `row[i]`, where
    /// `leaving = leaving(cod f)`, for `f` in increasing order. Only the
    /// ranges of composites are checked here (an entry left unwritten is
    /// out of range); the caller checks the axioms. A resource checkpoint
    /// is taken before each row.
    fn build_rows(
        self,
        mut fill: impl FnMut(u32, &[u32], &mut [u32]) -> Result<()>,
    ) -> Result<ValidatedFinCat> {
        let (o, m) = (self.objects, self.dom.len());
        // Counting sort of the morphisms by domain, then by codomain; a
        // morphism list per object comes out increasing.
        let mut starts = vec![0usize; 2 * (o + 1)];
        let mut lists = vec![0u32; 2 * m];
        for (part, ends) in [&self.dom, &self.cod].into_iter().enumerate() {
            let start = &mut starts[part * (o + 1)..(part + 1) * (o + 1)];
            start[0] = part * m;
            for &c in ends {
                start[c as usize + 1] += 1;
            }
            for c in 0..o {
                start[c + 1] += start[c];
            }
            // `start[c]` serves as the cursor of `c`, ending at the old
            // `start[c + 1]`; shifting restores it.
            for (f, &c) in ends.iter().enumerate() {
                lists[start[c as usize]] = f as u32;
                start[c as usize] += 1;
            }
            for c in (1..=o).rev() {
                start[c] = start[c - 1];
            }
            start[0] = part * m;
        }
        let mut slot = vec![0u32; m];
        for c in 0..o {
            for (i, &f) in lists[starts[c]..starts[c + 1]].iter().enumerate() {
                slot[f as usize] = i as u32;
            }
        }
        let mut row = Vec::with_capacity(m);
        let mut pairs = 0usize;
        for &b in &self.cod {
            row.push(pairs);
            let b = b as usize;
            pairs = pairs
                .checked_add(starts[b + 1] - starts[b])
                .ok_or(Error::TooLarge(usize::MAX))?;
        }
        let mut table = vec![u32::MAX; pairs];
        for (f, &b) in self.cod.iter().enumerate() {
            checkpoint()?;
            let b = b as usize;
            let leaving = &lists[starts[b]..starts[b + 1]];
            let out = &mut table[row[f]..row[f] + leaving.len()];
            fill(f as u32, leaving, out)?;
            if let Some(i) = out.iter().position(|&h| h as usize >= m) {
                return Err(Error::OutOfRange {
                    what: "compose",
                    index: f * m + leaving[i] as usize,
                    value: out[i],
                });
            }
        }
        let mut category = ValidatedFinCat {
            objects: o,
            dom: self.dom,
            cod: self.cod,
            identity: self.identity,
            starts,
            lists,
            slot,
            row,
            table,
            generators: Vec::new(),
            by_domain: Vec::new(),
            by_domain_starts: Vec::new(),
        };
        category.generators = category.choose_generators()?;
        // The generators by domain, increasing within each domain: a
        // counting sort over the morphisms in increasing order.
        let mut is_generator = vec![false; m];
        let mut by_domain_starts = vec![0usize; o + 1];
        for &g in &category.generators {
            is_generator[g as usize] = true;
            by_domain_starts[category.dom[g as usize] as usize + 1] += 1;
        }
        for c in 0..o {
            by_domain_starts[c + 1] += by_domain_starts[c];
        }
        let mut cursor = by_domain_starts.clone();
        let mut by_domain = vec![0u32; category.generators.len()];
        for g in (0..m as u32).filter(|&g| is_generator[g as usize]) {
            let c = category.dom[g as usize] as usize;
            by_domain[cursor[c]] = g;
            cursor[c] += 1;
        }
        category.by_domain = by_domain;
        category.by_domain_starts = by_domain_starts;
        Ok(category)
    }
}

/// Associativity on every triple of a square table (`None` where a pair
/// does not compose), reporting the first failure in `(f, g, h)` order.
fn square_associativity(m: usize, compose: impl Fn(usize, usize) -> Option<u32>) -> Result<()> {
    for f in 0..m {
        for g in 0..m {
            let Some(fg) = compose(f, g) else {
                continue;
            };
            for h in 0..m {
                if let Some(gh) = compose(g, h) {
                    if compose(fg as usize, h) != compose(f, gh as usize) {
                        return Err(Error::Associativity {
                            first: f as u32,
                            second: g as u32,
                            third: h as u32,
                        });
                    }
                }
            }
        }
    }
    Ok(())
}

fn length(what: &'static str, expected: usize, actual: usize) -> Result<()> {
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
fn range(what: &'static str, values: &[u32], bound: usize) -> Result<()> {
    match values.iter().position(|&v| v as usize >= bound) {
        Some(index) => Err(Error::OutOfRange {
            what,
            index,
            value: values[index],
        }),
        None => Ok(()),
    }
}

impl ValidatedFinCat {
    /// Checks, in order: table lengths; ranges; that `identity[c]` is an
    /// endomorphism of `c`; that `f ; g` is defined exactly for composable
    /// pairs; that it goes from `dom f` to `cod g`; both identity laws; and
    /// associativity (Light's test, see the module documentation). Reading
    /// the square table costs `m²`; everything after it costs at most the
    /// number of composable pairs times the size of a generating set.
    pub fn new(data: FinCatData) -> Result<Self> {
        let m = data.dom.len();
        length(
            "compose",
            m.checked_mul(m).ok_or(Error::TooLarge(m))?,
            data.compose.len(),
        )?;
        let shape = Shape::new(data.objects, data.dom, data.cod, data.identity)?;
        if let Some(index) = data
            .compose
            .iter()
            .position(|v| v.is_some_and(|h| h as usize >= m))
        {
            return Err(Error::OutOfRange {
                what: "compose",
                index,
                value: data.compose[index].unwrap(),
            });
        }
        // Everything but associativity is checked on the square table, so a
        // table failing those checks is rejected before anything is built.
        let (dom, cod, compose) = (&shape.dom, &shape.cod, &data.compose);
        for f in 0..m {
            for g in 0..m {
                match compose[f * m + g] {
                    Some(h) if cod[f] == dom[g] => {
                        if dom[h as usize] != dom[f] || cod[h as usize] != cod[g] {
                            return Err(Error::CompositeEndpoints {
                                first: f as u32,
                                second: g as u32,
                            });
                        }
                    }
                    None if cod[f] != dom[g] => {}
                    _ => {
                        return Err(Error::CompositionDomain {
                            first: f as u32,
                            second: g as u32,
                        });
                    }
                }
            }
        }
        for f in 0..m {
            let (a, b) = (
                shape.identity[dom[f] as usize],
                shape.identity[cod[f] as usize],
            );
            if compose[a as usize * m + f] != Some(f as u32)
                || compose[f * m + b as usize] != Some(f as u32)
            {
                return Err(Error::IdentityLaw { morphism: f as u32 });
            }
        }
        // A small table is checked on every triple in place, so that most
        // rejected tables cost no allocation (enumerations try many).
        let small = m <= SMALL_TABLE;
        if small {
            square_associativity(m, |f, g| compose[f * m + g])?;
        }
        let compose = data.compose;
        let category = shape.build(|f, g| Ok(compose[f as usize * m + g as usize].unwrap()))?;
        if !small {
            category.check_associativity()?;
        }
        Ok(category)
    }

    /// Like [`Self::new`], but the composites are given by a function that
    /// is called once for each composable pair `(f, g)` (and never for
    /// others), so no `m²` table is built. `None` from `compose` is reported
    /// as [`Error::CompositionDomain`].
    pub fn from_fn(
        objects: usize,
        dom: Vec<u32>,
        cod: Vec<u32>,
        identity: Vec<u32>,
        mut compose: impl FnMut(u32, u32) -> Option<u32>,
    ) -> Result<Self> {
        let category = Shape::new(objects, dom, cod, identity)?.build(|f, g| {
            compose(f, g).ok_or(Error::CompositionDomain {
                first: f,
                second: g,
            })
        })?;
        category.check_endpoints_and_identities()?;
        category.check_associativity()?;
        Ok(category)
    }

    /// Like [`Self::from_fn`], but the composites are given row by row:
    /// `fill(f, leaving, row)` writes `f ; leaving[i]` into `row[i]`, where
    /// `leaving` is `leaving(cod f)` in increasing order, called once for
    /// every morphism `f` in increasing order. A producer that computes a
    /// row from its earlier entries (along a spanning tree of the morphisms
    /// out of `cod f`, say) avoids a call per pair. An entry left unwritten,
    /// or out of range, is [`Error::OutOfRange`]; then every axiom is
    /// checked as by [`Self::from_fn`].
    pub fn from_rows(
        objects: usize,
        dom: Vec<u32>,
        cod: Vec<u32>,
        identity: Vec<u32>,
        mut fill: impl FnMut(u32, &[u32], &mut [u32]) -> Result<()>,
    ) -> Result<Self> {
        let category = Shape::new(objects, dom, cod, identity)?.build_rows(&mut fill)?;
        category.check_endpoints_and_identities()?;
        category.check_associativity()?;
        Ok(category)
    }

    /// [`Self::from_fn`] for constructions whose endpoints, identity laws
    /// and associativity hold by proof; every caller states the proof.
    /// Ranges and composability are still checked, and so is everything
    /// else in debug builds (the tests exercise the proofs), but release
    /// builds skip the endpoint, identity and associativity passes.
    pub(crate) fn from_fn_proven(
        objects: usize,
        dom: Vec<u32>,
        cod: Vec<u32>,
        identity: Vec<u32>,
        mut compose: impl FnMut(u32, u32) -> Option<u32>,
    ) -> Result<Self> {
        let category = Shape::new(objects, dom, cod, identity)?.build(|f, g| {
            compose(f, g).ok_or(Error::CompositionDomain {
                first: f,
                second: g,
            })
        })?;
        if cfg!(debug_assertions) {
            let checked = category
                .check_endpoints_and_identities()
                .and_then(|()| category.check_associativity());
            match checked {
                // A resource limit only cuts the debug check short, so
                // that debug and release builds fail alike.
                Ok(()) | Err(Error::Engine(_)) => {}
                Err(e) => panic!("a proven construction failed its check: {e}"),
            }
        }
        Ok(category)
    }

    /// Endpoints of composites and the identity laws (a resource
    /// checkpoint per row).
    fn check_endpoints_and_identities(&self) -> Result<()> {
        let m = self.morphism_count() as u32;
        for f in 0..m {
            checkpoint()?;
            for (&g, &h) in self.leaving(self.cod(f)).iter().zip(self.row_of(f)) {
                if self.dom(h) != self.dom(f) || self.cod(h) != self.cod(g) {
                    return Err(Error::CompositeEndpoints {
                        first: f,
                        second: g,
                    });
                }
            }
        }
        for f in 0..m {
            let (a, b) = (self.dom(f), self.cod(f));
            if self.compose(self.identity(a), f) != f || self.compose(f, self.identity(b)) != f {
                return Err(Error::IdentityLaw { morphism: f });
            }
        }
        Ok(())
    }

    /// Associativity by Light's test (see the module documentation),
    /// assuming endpoints and identity laws.
    fn check_associativity(&self) -> Result<()> {
        // Light's test costs `Σ_{s∈S} |in(dom s)| · |out(cod s)|`; when all
        // middle morphisms together cost little more than one pass over the
        // table, they are checked directly.
        let m = self.morphism_count();
        let triples = (0..m as u32).fold(0usize, |sum, g| {
            sum.saturating_add(
                self.arriving(self.dom(g))
                    .len()
                    .saturating_mul(self.leaving(self.cod(g)).len()),
            )
        });
        let all: Vec<u32>;
        let middles: &[u32] = if triples <= 8 * (self.composable_pairs() + m) {
            all = (0..m as u32).filter(|&g| !self.is_identity(g)).collect();
            &all
        } else {
            self.generating_set()
        };
        // For `s: a → b` and `h` the `i`-th morphism leaving `b`:
        // `(f ; s) ; h` is entry `i` of the row of `f ; s` (indexed like
        // `leaving(b)`), and `f ; (s ; h)` is entry `slot(s ; h)` of the row
        // of `f` (indexed like `leaving(a)`). The positions `slot(s ; h)`
        // are computed once per `s`, so each `f` is one comparison of a row
        // with a gathered row. Identities `h` compare equal by the identity
        // laws, so they need no exception.
        let mut position: Vec<usize> = Vec::new();
        for &s in middles {
            let (a, b) = (self.dom(s), self.cod(s));
            position.clear();
            position.extend(self.row_of(s).iter().map(|&sh| self.slot(sh)));
            for &f in self.arriving(a) {
                if self.is_identity(f) {
                    continue;
                }
                checkpoint()?;
                let (row_fs, row_f) = (self.row_of(self.compose(f, s)), self.row_of(f));
                if let Some(i) = row_fs
                    .iter()
                    .zip(&position)
                    .position(|(&x, &p)| x != row_f[p])
                {
                    return Err(Error::Associativity {
                        first: f,
                        second: s,
                        third: self.leaving(b)[i],
                    });
                }
            }
        }
        Ok(())
    }

    /// A set `S` of non-identity morphisms such that every non-identity
    /// morphism is a composite `s₁ ; … ; s_k` of elements of `S`, fixed at
    /// construction. It is chosen in two passes, in increasing order within
    /// each: first every *irreducible* morphism (a non-identity that is not
    /// a composite of two non-identities), then every morphism that is not a
    /// composite of the members chosen before it. So no member is a
    /// composite of the earlier ones.
    ///
    /// Every generating set of non-identities contains the irreducible
    /// morphisms: if `x = s₁ ; (s₂ ; … ; s_k)` with `k ≥ 2`, irreducibility
    /// forces `s₂ ; … ; s_k` to be an identity, so `x = s₁`. When the
    /// category is skeletal and its only endomorphisms are identities (a
    /// finite poset, the free category on an acyclic graph), the
    /// irreducibles alone generate, so `S` is the unique minimal
    /// generating set: a factorisation into non-identities visits pairwise
    /// distinct objects (a repeated object would give a non-identity
    /// endomorphism or an isomorphism between distinct objects), so it has
    /// fewer than `objects` factors, and a longest one consists of
    /// irreducibles. For a chain of `n` objects `S` is the `n − 1` covering
    /// arrows. For a group of order `n ≥ 3` nothing is irreducible
    /// (`g = (g h⁻¹) ; h` for any `h ∉ {1, g}`), and `|S| ≤ log₂ n`: the
    /// composites of `S` form the subgroup `⟨S⟩`, and each new member lies
    /// outside the subgroup of the earlier ones, so by Lagrange the order
    /// at least doubles. At the other extreme, in a null semigroup (every
    /// product of two elements is the zero `z`) every element but `z` is
    /// irreducible, so `|S| ≥ m - 2` and Light's test costs as much as
    /// checking every triple.
    ///
    /// **Cost** `O(P + m)` for `P` composable pairs (one pass over the
    /// table for the irreducibles; the closure meets each composable pair
    /// `(e, s)` at most once, because reached morphisms are kept by
    /// codomain and members by domain).
    ///
    /// **Pruning.** Light's test costs `Σ_{s∈S} |in(dom s)| · |out(cod s)|`,
    /// so a smaller `S` pays. After the two passes, each member of the
    /// second pass is dropped, in order, if the remaining members still
    /// generate; the closures tried cost at most `P + m` compositions in
    /// all (no more than one pass over the table), and pruning stops when
    /// that is spent. Dropping members keeps the others in order, so still
    /// no member is a composite of the earlier ones; the irreducible
    /// members are never dropped (every generating set needs them).
    pub fn generating_set(&self) -> &[u32] {
        &self.generators
    }

    /// The members of [`Self::generating_set`] with domain `object`, in
    /// increasing order.
    pub fn generators_leaving(&self, object: u32) -> &[u32] {
        let c = object as usize;
        &self.by_domain[self.by_domain_starts[c]..self.by_domain_starts[c + 1]]
    }

    /// See [`Self::generating_set`]. Only the identity laws are assumed (it
    /// runs before the associativity check); without associativity
    /// "composite" means a left-bracketed word.
    fn choose_generators(&self) -> Result<Vec<u32>> {
        let m = self.morphism_count();
        let mut composite = vec![false; m];
        for f in 0..m as u32 {
            checkpoint()?;
            if self.is_identity(f) {
                continue;
            }
            for (&g, &fg) in self.leaving(self.cod(f)).iter().zip(self.row_of(f)) {
                if !self.is_identity(g) {
                    composite[fg as usize] = true;
                }
            }
        }
        let mut reached = vec![false; m];
        for &id in &self.identity {
            reached[id as usize] = true;
        }
        // Reached non-identity morphisms by codomain, members by domain, and
        // the queue of reached morphisms still to be composed with members.
        let mut ending: Vec<Vec<u32>> = vec![Vec::new(); self.objects];
        let mut starting: Vec<Vec<u32>> = vec![Vec::new(); self.objects];
        let mut queue: Vec<u32> = Vec::new();
        let mut head = 0;
        let mut generators = Vec::new();
        let irreducible = (0..m as u32).filter(|&f| !self.is_identity(f) && !composite[f as usize]);
        let irreducible_count = irreducible.clone().count();
        for f in irreducible.chain(0..m as u32) {
            if reached[f as usize] {
                continue;
            }
            checkpoint()?;
            let a = self.dom(f) as usize;
            // Morphisms reached so far have met the earlier members (the
            // queue is empty); they meet `f` here, later ones below.
            let earlier = ending[a].len();
            generators.push(f);
            starting[a].push(f);
            let mut reach = |x: u32, ending: &mut Vec<Vec<u32>>, queue: &mut Vec<u32>| {
                if !std::mem::replace(&mut reached[x as usize], true) {
                    ending[self.cod(x) as usize].push(x);
                    queue.push(x);
                }
            };
            reach(f, &mut ending, &mut queue);
            for i in 0..earlier {
                let x = self.compose(ending[a][i], f);
                reach(x, &mut ending, &mut queue);
            }
            while head < queue.len() {
                let e = queue[head];
                head += 1;
                let b = self.cod(e) as usize;
                for &s in &starting[b] {
                    reach(self.compose(e, s), &mut ending, &mut queue);
                }
            }
        }
        // Pruning (see the documentation).
        let mut budget = self.composable_pairs().saturating_add(m);
        let mut i = irreducible_count;
        while i < generators.len() {
            let candidate = generators.remove(i);
            match self.generates(&generators, &mut budget)? {
                Some(true) => {}
                Some(false) => {
                    generators.insert(i, candidate);
                    i += 1;
                }
                None => {
                    generators.insert(i, candidate);
                    break;
                }
            }
        }
        Ok(generators)
    }

    /// Whether `generators` generate every non-identity morphism, by a
    /// closure under composing on the right; `None` once `budget`
    /// compositions are spent (each composition is charged).
    fn generates(&self, generators: &[u32], budget: &mut usize) -> Result<Option<bool>> {
        let (o, m) = (self.objects, self.morphism_count());
        let mut by_domain: Vec<Vec<u32>> = vec![Vec::new(); o];
        for &g in generators {
            by_domain[self.dom(g) as usize].push(g);
        }
        let mut reached = vec![false; m];
        for &id in &self.identity {
            reached[id as usize] = true;
        }
        let mut queue: Vec<u32> = Vec::new();
        for &g in generators {
            if !std::mem::replace(&mut reached[g as usize], true) {
                queue.push(g);
            }
        }
        let mut head = 0;
        while head < queue.len() {
            let e = queue[head];
            head += 1;
            let leaving = &by_domain[self.cod(e) as usize];
            if *budget < leaving.len() {
                return Ok(None);
            }
            *budget -= leaving.len();
            if head % 1024 == 0 {
                checkpoint()?;
            }
            for &s in leaving {
                let x = self.compose(e, s);
                if !std::mem::replace(&mut reached[x as usize], true) {
                    queue.push(x);
                }
            }
        }
        Ok(Some(reached.iter().all(|&r| r)))
    }

    /// The category of a preorder on `0..n`: one morphism `a -> b` for each
    /// pair with `leq(a, b)`, composed by transitivity. Fails unless `leq`
    /// is reflexive and transitive. Builds only the `O(n³)` composable
    /// pairs, never the square table.
    ///
    /// Reflexivity is checked by the identities and transitivity by the
    /// composites (a missing `a -> c` is [`Error::CompositionDomain`]); the
    /// other axioms hold because a category with at most one morphism
    /// between two objects has its composites fixed by their endpoints.
    pub fn preorder(n: usize, leq: impl Fn(u32, u32) -> bool) -> Result<Self> {
        let cells = n.checked_mul(n).ok_or(Error::TooLarge(n))?;
        let mut index = vec![u32::MAX; cells];
        let (mut dom, mut cod) = (Vec::new(), Vec::new());
        for a in 0..n as u32 {
            for b in 0..n as u32 {
                if leq(a, b) {
                    let f = u32::try_from(dom.len()).map_err(|_| Error::TooLarge(dom.len()))?;
                    index[a as usize * n + b as usize] = f;
                    dom.push(a);
                    cod.push(b);
                }
            }
        }
        let identity = (0..n)
            .map(|a| match index[a * n + a] {
                u32::MAX => Err(Error::NotAnIdentity { object: a as u32 }),
                f => Ok(f),
            })
            .collect::<Result<_>>()?;
        let (d, c) = (dom.clone(), cod.clone());
        Self::from_fn_proven(n, dom, cod, identity, |f, g| {
            let h = index[d[f as usize] as usize * n + c[g as usize] as usize];
            (h != u32::MAX).then_some(h)
        })
    }

    /// The one-object category of the monoid on `0..table.len()` with
    /// product `table[a][b]` (read as `a ; b`) and unit `unit`. Fails unless
    /// the table is associative with that unit. A group gives `BG`.
    pub fn monoid(table: &[Vec<u32>], unit: u32) -> Result<Self> {
        let m = table.len();
        if let Some(row) = table.iter().find(|row| row.len() != m) {
            return Err(Error::WrongLength {
                what: "monoid table row",
                expected: m,
                actual: row.len(),
            });
        }
        let compose = |a: u32, b: u32| Some(table[a as usize][b as usize]);
        if m <= SMALL_TABLE
            && (unit as usize) < m
            && table.iter().flatten().all(|&h| (h as usize) < m)
        {
            // Checked on the square table before anything is built, as in
            // `new`; having passed, the axioms need no second pass.
            let u = unit as usize;
            if let Some(f) = (0..m).find(|&f| table[u][f] != f as u32 || table[f][u] != f as u32) {
                return Err(Error::IdentityLaw { morphism: f as u32 });
            }
            square_associativity(m, |a, b| Some(table[a][b]))?;
            return Self::from_fn_proven(1, vec![0; m], vec![0; m], vec![unit], compose);
        }
        Self::from_fn(1, vec![0; m], vec![0; m], vec![unit], compose)
    }

    /// The square-table description of this category.
    pub fn to_data(&self) -> FinCatData {
        let m = self.morphism_count();
        let mut compose = vec![None; m * m];
        for f in 0..m as u32 {
            for (&g, &h) in self.leaving(self.cod(f)).iter().zip(self.row_of(f)) {
                compose[f as usize * m + g as usize] = Some(h);
            }
        }
        FinCatData {
            objects: self.objects,
            dom: self.dom.clone(),
            cod: self.cod.clone(),
            identity: self.identity.clone(),
            compose,
        }
    }
    pub fn object_count(&self) -> usize {
        self.objects
    }
    pub fn morphism_count(&self) -> usize {
        self.dom.len()
    }
    /// The number of composable pairs, i.e. of stored composites.
    pub fn composable_pairs(&self) -> usize {
        self.table.len()
    }
    pub fn dom(&self, f: u32) -> u32 {
        self.dom[f as usize]
    }
    pub fn cod(&self, f: u32) -> u32 {
        self.cod[f as usize]
    }
    pub fn identity(&self, object: u32) -> u32 {
        self.identity[object as usize]
    }
    pub fn is_identity(&self, f: u32) -> bool {
        self.identity(self.dom(f)) == f
    }
    /// `f ; g`, if `cod f = dom g`.
    pub fn then(&self, f: u32, g: u32) -> Option<u32> {
        (self.cod(f) == self.dom(g)).then(|| self.compose(f, g))
    }
    /// `f ; g` for a composable pair (unchecked beyond indexing).
    /// The position of `g` in `leaving(dom g)`.
    pub(crate) fn slot(&self, g: u32) -> usize {
        self.slot[g as usize] as usize
    }
    pub(crate) fn compose(&self, f: u32, g: u32) -> u32 {
        self.table[self.row[f as usize] + self.slot[g as usize] as usize]
    }
    /// The composites `f ; g` for `g` in `leaving(cod f)`, in that order.
    pub fn row_of(&self, f: u32) -> &[u32] {
        let start = self.row[f as usize];
        let len = self.leaving(self.cod(f)).len();
        &self.table[start..start + len]
    }
    /// The morphisms with domain `object`, in increasing order.
    pub fn leaving(&self, object: u32) -> &[u32] {
        let c = object as usize;
        &self.lists[self.starts[c]..self.starts[c + 1]]
    }
    /// The morphisms with codomain `object`, in increasing order.
    pub fn arriving(&self, object: u32) -> &[u32] {
        let c = object as usize;
        let o = self.objects;
        &self.lists[self.starts[o + 1 + c]..self.starts[o + 2 + c]]
    }
}
