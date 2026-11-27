//! The word problem of a finitely presented category by Knuth–Bendix
//! completion, and what a complete rewriting system decides: equality of
//! morphisms, the cardinality of every hom-set (finite or infinite), the
//! morphisms themselves, and the finite category when it is finite.
//!
//! **Rules.** A rule `l → r` rewrites a factor `l` of a path to `r`; both
//! are words with the same start and end, so rewriting keeps paths
//! composable and endpoints fixed. Rules are oriented by shortlex (longer
//! first, then lexicographic by generator index), a well-order compatible
//! with concatenation, so rewriting terminates.
//!
//! **Completion.** Equations are reduced and oriented into rules; each new
//! rule removes the rules whose left side contains its own (they return as
//! equations) and normalizes every right side. When no equation is
//! pending, the next rule (in order of creation) is overlapped with every
//! earlier one and with itself: for `l₁ = x y`, `l₂ = y z` (`y` non-empty)
//! the critical pair `(r₁ z, x r₂)` becomes an equation. Completion stops
//! when every rule has been overlapped and no equation is pending, or at
//! [`Limits::max_rules`] / [`Limits::max_length`] (it need not terminate:
//! the word problem is undecidable in general).
//!
//! **Certificate** ([`Rewriting::verify`], run before a system is
//! returned): every rule decreases in shortlex and keeps endpoints; every
//! overlap and every inclusion of two left sides is joinable; and both
//! sides of every equation of the presentation have equal normal forms.
//! By Newman's lemma a terminating, locally confluent system is confluent,
//! so normal forms are unique; with the last condition, equal normal forms
//! imply equality in the presented category. Every rule is a consequence of
//! the equations by construction (completion only orients equations and
//! critical pairs derived from them), so the converse holds too.
//!
//! **Hom-sets.** The irreducible words are those avoiding every left side
//! as a factor. They are the walks of the Aho–Corasick automaton of the
//! left sides that avoid accepting states, tracked together with the
//! current object; this automaton is deterministic, so walks and words
//! correspond. `|C(a, b)|` is the number of such walks from `(root, a)` to
//! states at `b`: infinite iff one of them passes through a cycle, and
//! otherwise counted on the acyclic graph of strongly connected components.
use crate::Limits;
use crate::error::{Error, Result};
use crate::presentation::Presentation;
use caylex_core::GroupOrder;
use caylex_cset::Path;
use caylex_fincat::ValidatedFinCat;
use std::cmp::Ordering;
use std::collections::{HashMap, VecDeque};
use std::sync::Arc;

const NONE: u32 = u32::MAX;
const ROOT: u32 = 0;

/// A rewriting rule `lhs → rhs` between words from `start`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Rule {
    pub start: u32,
    pub lhs: Vec<u32>,
    pub rhs: Vec<u32>,
}

/// Shortlex: length first, then lexicographic.
fn shortlex(a: &[u32], b: &[u32]) -> Ordering {
    a.len().cmp(&b.len()).then_with(|| a.cmp(b))
}
fn contains(haystack: &[u32], needle: &[u32]) -> bool {
    needle.len() <= haystack.len() && haystack.windows(needle.len()).any(|w| w == needle)
}

/// The Aho–Corasick automaton of the left sides, with a complete
/// transition table.
#[derive(Clone, Debug)]
struct Automaton {
    letters: usize,
    next: Vec<u32>,
    /// A rule whose left side is a suffix of the word read, or `NONE`.
    matched: Vec<u32>,
}
impl Automaton {
    fn build(letters: usize, rules: &[Rule]) -> Self {
        let mut next = vec![NONE; letters];
        let mut terminal = vec![NONE];
        for (i, rule) in rules.iter().enumerate() {
            let mut node = ROOT as usize;
            for &a in &rule.lhs {
                let slot = node * letters + a as usize;
                if next[slot] == NONE {
                    next[slot] = terminal.len() as u32;
                    terminal.push(NONE);
                    next.extend(std::iter::repeat_n(NONE, letters));
                }
                node = next[slot] as usize;
            }
            if terminal[node] == NONE {
                terminal[node] = i as u32;
            }
        }
        let nodes = terminal.len();
        let mut fail = vec![ROOT; nodes];
        let mut matched = vec![NONE; nodes];
        let mut queue = VecDeque::new();
        for child in next.iter_mut().take(letters) {
            if *child == NONE {
                *child = ROOT;
            } else {
                queue.push_back(*child);
            }
        }
        while let Some(u) = queue.pop_front() {
            let u = u as usize;
            matched[u] = if terminal[u] != NONE {
                terminal[u]
            } else {
                matched[fail[u] as usize]
            };
            for a in 0..letters {
                let slot = u * letters + a;
                let fallback = next[fail[u] as usize * letters + a];
                if next[slot] == NONE {
                    next[slot] = fallback;
                } else {
                    fail[next[slot] as usize] = fallback;
                    queue.push_back(next[slot]);
                }
            }
        }
        Self {
            letters,
            next,
            matched,
        }
    }
    fn step(&self, node: u32, letter: u32) -> u32 {
        self.next[node as usize * self.letters + letter as usize]
    }
}

/// The normal form of `word`: letters are read onto a stack with the
/// automaton's state after each; when a left side ends on top, it is
/// popped and its right side pushed back onto the input.
fn reduce(automaton: &Automaton, rules: &[Rule], word: &[u32]) -> Vec<u32> {
    let mut input: Vec<u32> = word.iter().rev().copied().collect();
    let mut out: Vec<u32> = Vec::with_capacity(word.len());
    let mut states: Vec<u32> = vec![ROOT];
    while let Some(a) = input.pop() {
        let s = automaton.step(*states.last().expect("the root"), a);
        out.push(a);
        states.push(s);
        let r = automaton.matched[s as usize];
        if r != NONE {
            let rule = &rules[r as usize];
            out.truncate(out.len() - rule.lhs.len());
            states.truncate(states.len() - rule.lhs.len());
            input.extend(rule.rhs.iter().rev());
        }
    }
    out
}

/// A confluent, terminating rewriting system for a presentation, checked
/// by [`Rewriting::verify`].
#[derive(Clone, Debug)]
pub struct Rewriting {
    presentation: Arc<Presentation>,
    rules: Vec<Rule>,
    automaton: Automaton,
}

/// The cardinality of a hom-set.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum HomSize {
    Finite(GroupOrder),
    Infinite,
}

impl Rewriting {
    /// Knuth–Bendix completion (see the module documentation), then the
    /// certificate.
    pub fn complete(presentation: Arc<Presentation>, limits: &Limits) -> Result<Self> {
        let _scope = caylex_core::ResourceScope::enter(limits.resources())?;
        let letters = presentation.generator_count();
        // (serial, rule); serials give the order of creation.
        let mut rules: Vec<(usize, Rule)> = Vec::new();
        let mut pending: VecDeque<(u32, Vec<u32>, Vec<u32>)> =
            presentation.equations().iter().cloned().collect();
        let mut serial = 0usize;
        let mut processed = 0usize;
        let mut automaton = Automaton::build(letters, &[]);
        let current =
            |rules: &[(usize, Rule)]| rules.iter().map(|(_, r)| r.clone()).collect::<Vec<_>>();
        let mut plain: Vec<Rule> = Vec::new();
        loop {
            caylex_core::resources::checkpoint()?;
            if let Some((start, u, v)) = pending.pop_front() {
                let (u, v) = (
                    reduce(&automaton, &plain, &u),
                    reduce(&automaton, &plain, &v),
                );
                if u == v {
                    continue;
                }
                let (lhs, rhs) = if shortlex(&u, &v) == Ordering::Greater {
                    (u, v)
                } else {
                    (v, u)
                };
                if lhs.len() > limits.max_length || rules.len() >= limits.max_rules {
                    return Err(Error::CompletionLimit { rules: rules.len() });
                }
                let new_serial = serial;
                serial += 1;
                // Rules whose left side contains the new one return as
                // equations.
                let mut kept = Vec::with_capacity(rules.len() + 1);
                for (s, rule) in rules.drain(..) {
                    if contains(&rule.lhs, &lhs) {
                        pending.push_back((rule.start, rule.lhs, rule.rhs));
                    } else {
                        kept.push((s, rule));
                    }
                }
                kept.push((new_serial, Rule { start, lhs, rhs }));
                rules = kept;
                plain = current(&rules);
                automaton = Automaton::build(letters, &plain);
                for i in 0..rules.len() {
                    let rhs = reduce(&automaton, &plain, &rules[i].1.rhs);
                    rules[i].1.rhs = rhs.clone();
                    plain[i].rhs = rhs;
                }
                continue;
            }
            // Overlap the next rule with every earlier one and itself.
            let Some(i) = rules.iter().position(|(s, _)| *s >= processed) else {
                break;
            };
            let t = rules[i].0;
            for j in 0..rules.len() {
                if rules[j].0 <= t {
                    overlaps(&rules[i].1, &rules[j].1, &mut pending);
                    if j != i {
                        overlaps(&rules[j].1, &rules[i].1, &mut pending);
                    }
                }
            }
            processed = t + 1;
        }
        let system = Self {
            presentation,
            rules: plain,
            automaton,
        };
        system.verify()?;
        Ok(system)
    }

    pub fn presentation(&self) -> &Arc<Presentation> {
        &self.presentation
    }
    pub fn rules(&self) -> &[Rule] {
        &self.rules
    }
    pub(crate) fn reduce(&self, word: &[u32]) -> Vec<u32> {
        reduce(&self.automaton, &self.rules, word)
    }
    /// The normal form of a path.
    pub fn normal_form(&self, path: &Path) -> Result<Path> {
        let (start, letters) = self.presentation.letters(path)?;
        Ok(self.presentation.path(start, &self.reduce(&letters)))
    }
    /// Whether two paths are equal in the presented category.
    pub fn equal(&self, a: &Path, b: &Path) -> Result<bool> {
        let ((sa, la), (sb, lb)) = (self.presentation.letters(a)?, self.presentation.letters(b)?);
        let p = &self.presentation;
        Ok(sa == sb && p.end(sa, &la) == p.end(sb, &lb) && self.reduce(&la) == self.reduce(&lb))
    }

    /// The certificate of the module documentation.
    pub fn verify(&self) -> Result<()> {
        let p = &self.presentation;
        for rule in &self.rules {
            if rule.lhs.is_empty()
                || shortlex(&rule.lhs, &rule.rhs) != Ordering::Greater
                || p.end(rule.start, &rule.lhs).is_none()
                || p.end(rule.start, &rule.lhs) != p.end(rule.start, &rule.rhs)
            {
                return Err(Error::CertificateRejected("a rule"));
            }
        }
        let joinable = |w1: &[u32], w2: &[u32], word: &[u32]| {
            if self.reduce(w1) == self.reduce(w2) {
                Ok(())
            } else {
                Err(Error::NotConfluent {
                    word: word.to_vec(),
                })
            }
        };
        for (i, a) in self.rules.iter().enumerate() {
            for (j, b) in self.rules.iter().enumerate() {
                // Proper overlaps: a = x y, b = y z.
                for k in 1..a.lhs.len().min(b.lhs.len()) {
                    if a.lhs[a.lhs.len() - k..] == b.lhs[..k] {
                        let mut word = a.lhs.clone();
                        word.extend_from_slice(&b.lhs[k..]);
                        let mut w1 = a.rhs.clone();
                        w1.extend_from_slice(&b.lhs[k..]);
                        let mut w2 = a.lhs[..a.lhs.len() - k].to_vec();
                        w2.extend_from_slice(&b.rhs);
                        joinable(&w1, &w2, &word)?;
                    }
                }
                // Inclusions: a = x b z.
                if i != j && b.lhs.len() <= a.lhs.len() {
                    for at in 0..=a.lhs.len() - b.lhs.len() {
                        if a.lhs[at..at + b.lhs.len()] == b.lhs[..] {
                            let mut w2 = a.lhs[..at].to_vec();
                            w2.extend_from_slice(&b.rhs);
                            w2.extend_from_slice(&a.lhs[at + b.lhs.len()..]);
                            joinable(&a.rhs, &w2, &a.lhs)?;
                        }
                    }
                }
            }
        }
        for (_, l, r) in p.equations() {
            joinable(l, r, l)?;
        }
        Ok(())
    }

    /// The irreducible words from the objects `roots` as a graph of
    /// automaton states `(node, object)`, with the number of words reaching
    /// each state (`None`: infinitely many).
    fn walks(&self, roots: &[u32]) -> (Vec<(u32, u32)>, Vec<Option<GroupOrder>>) {
        let p = &self.presentation;
        let mut index: HashMap<(u32, u32), usize> = HashMap::new();
        let mut states: Vec<(u32, u32)> = roots.iter().map(|&a| (ROOT, a)).collect();
        for (i, &key) in states.iter().enumerate() {
            index.insert(key, i);
        }
        let mut edges: Vec<Vec<usize>> = vec![Vec::new(); states.len()];
        let mut head = 0;
        while head < states.len() {
            let (node, object) = states[head];
            for &g in p.leaving(object) {
                let next = self.automaton.step(node, g);
                if self.automaton.matched[next as usize] != NONE {
                    continue;
                }
                let key = (next, p.cod(g));
                let target = *index.entry(key).or_insert_with(|| {
                    states.push(key);
                    edges.push(Vec::new());
                    states.len() - 1
                });
                edges[head].push(target);
            }
            head += 1;
        }
        let components = strongly_connected(&edges);
        // Tarjan's algorithm lists components in reverse topological order;
        // counts flow forward, so process them in topological order.
        let mut count: Vec<Option<GroupOrder>> = vec![Some(GroupOrder::zero()); states.len()];
        for c in count.iter_mut().take(roots.len()) {
            *c = Some(GroupOrder::one());
        }
        let mut component_of = vec![0usize; states.len()];
        for (c, members) in components.iter().enumerate() {
            for &v in members {
                component_of[v] = c;
            }
        }
        for members in components.iter().rev() {
            let cyclic = members.len() > 1 || edges[members[0]].contains(&members[0]);
            if cyclic
                && members
                    .iter()
                    .any(|&v| count[v] != Some(GroupOrder::zero()))
            {
                for &v in members {
                    count[v] = None;
                }
            }
            for &v in members {
                for &w in &edges[v] {
                    if component_of[w] == component_of[v] {
                        continue;
                    }
                    count[w] = match (&count[w], &count[v]) {
                        (Some(x), Some(y)) => {
                            let mut sum = x.clone();
                            sum.add_order(y);
                            Some(sum)
                        }
                        _ => None,
                    };
                }
            }
        }
        (states, count)
    }

    /// `|C(a, b)|`.
    pub fn hom_size(&self, a: u32, b: u32) -> HomSize {
        self.hom_sizes(a).swap_remove(b as usize)
    }
    /// `|C(a, b)|` for every object `b`, from one count of the irreducible
    /// walks out of `a` (a state reached through a cycle is reached by
    /// infinitely many words, of pairwise different lengths; the others by
    /// the number counted along the acyclic part).
    pub fn hom_sizes(&self, a: u32) -> Vec<HomSize> {
        let (states, count) = self.walks(&[a]);
        let mut sizes = vec![HomSize::Finite(GroupOrder::zero()); self.presentation.object_count()];
        for (v, &(_, object)) in states.iter().enumerate() {
            let size = &mut sizes[object as usize];
            match (&mut *size, &count[v]) {
                (HomSize::Finite(total), Some(x)) => total.add_order(x),
                (_, None) => *size = HomSize::Infinite,
                (HomSize::Infinite, Some(_)) => {}
            }
        }
        sizes
    }
    /// Whether every hom-set is finite: no cycle of irreducible walks is
    /// reachable from any object (one pass from all objects at once).
    pub fn is_finite(&self) -> bool {
        let objects: Vec<u32> = (0..self.presentation.object_count() as u32).collect();
        self.walks(&objects).1.iter().all(Option::is_some)
    }

    /// The morphisms `a → b` given by words of length at most `max_length`,
    /// as normal forms in shortlex order; at most `limit` of them, else an
    /// error.
    pub fn morphisms(&self, a: u32, b: u32, max_length: usize, limit: usize) -> Result<Vec<Path>> {
        let mut out = Vec::new();
        self.irreducible(a, max_length, limit, &mut |word, end| {
            if end == b {
                out.push(word.to_vec());
            }
        })?;
        out.sort_by(|x, y| shortlex(x, y));
        Ok(out.iter().map(|w| self.presentation.path(a, w)).collect())
    }

    /// Calls `visit(word, end)` for every irreducible word from `a` of
    /// length at most `max_length`, failing after `limit` words.
    fn irreducible(
        &self,
        a: u32,
        max_length: usize,
        limit: usize,
        visit: &mut dyn FnMut(&[u32], u32),
    ) -> Result<()> {
        let p = &self.presentation;
        let mut word = Vec::new();
        let mut count = 0usize;
        // Depth-first over (node, object) with an explicit stack of
        // (state, next generator position).
        let mut stack: Vec<(u32, u32, usize)> = vec![(ROOT, a, 0)];
        visit(&word, a);
        count += 1;
        while let Some(&mut (node, object, ref mut position)) = stack.last_mut() {
            let leaving = p.leaving(object);
            if *position == leaving.len() || word.len() == max_length {
                stack.pop();
                word.pop();
                continue;
            }
            let g = leaving[*position];
            *position += 1;
            let next = self.automaton.step(node, g);
            if self.automaton.matched[next as usize] != NONE {
                continue;
            }
            word.push(g);
            count += 1;
            if count > limit {
                return Err(Error::TooLarge(limit));
            }
            caylex_core::resources::checkpoint()?;
            visit(&word, p.cod(g));
            stack.push((next, p.cod(g), 0));
        }
        Ok(())
    }

    /// The presented category as a finite category, with the normal form
    /// behind each morphism, if it is finite with at most `limit`
    /// morphisms, and the axioms checked again by `ValidatedFinCat::from_fn`.
    ///
    /// Composition: the morphism of a word is the composite of its letters,
    /// so `f ; h = f ; g_1 ; … ; g_k` for the normal form `g_1 … g_k` of `h`.
    /// The right action `f ; g` of each generator is tabulated once (one
    /// reduction per morphism and generator); a composite is then a fold of
    /// the table over the word of `h`, with no reduction or hashing.
    pub fn to_fincat(&self, limit: usize) -> Result<(ValidatedFinCat, Vec<Path>)> {
        if !self.is_finite() {
            return Err(Error::Infinite);
        }
        let p = &self.presentation;
        let mut words: Vec<(u32, Vec<u32>, u32)> = Vec::new();
        for a in 0..p.object_count() as u32 {
            let remaining = limit.saturating_sub(words.len());
            self.irreducible(a, usize::MAX, remaining, &mut |word, end| {
                words.push((a, word.to_vec(), end));
            })?;
        }
        let index: HashMap<(u32, Vec<u32>), u32> = words
            .iter()
            .enumerate()
            .map(|(i, (a, w, _))| ((*a, w.clone()), i as u32))
            .collect();
        let width = (0..p.object_count() as u32)
            .map(|a| p.leaving(a).len())
            .max()
            .unwrap_or(0);
        let mut slot = vec![0usize; p.generator_count()];
        for a in 0..p.object_count() as u32 {
            for (i, &g) in p.leaving(a).iter().enumerate() {
                slot[g as usize] = i;
            }
        }
        let mut act = vec![NONE; words.len() * width];
        for (f, (a, w, end)) in words.iter().enumerate() {
            caylex_core::resources::checkpoint()?;
            for &g in p.leaving(*end) {
                let mut v = w.clone();
                v.push(g);
                act[f * width + slot[g as usize]] = *index
                    .get(&(*a, self.reduce(&v)))
                    .ok_or(Error::CertificateRejected("a normal form"))?;
            }
        }
        let identity = (0..p.object_count() as u32)
            .map(|a| index[&(a, Vec::new())])
            .collect();
        let category = ValidatedFinCat::from_fn(
            p.object_count(),
            words.iter().map(|&(a, _, _)| a).collect(),
            words.iter().map(|&(_, _, b)| b).collect(),
            identity,
            |f, h| {
                Some(
                    words[h as usize]
                        .1
                        .iter()
                        .fold(f, |x, &g| act[x as usize * width + slot[g as usize]]),
                )
            },
        )?;
        let paths = words.iter().map(|(a, w, _)| p.path(*a, w)).collect();
        Ok((category, paths))
    }
}

/// The critical pairs of the proper overlaps of `a` followed by `b`.
fn overlaps(a: &Rule, b: &Rule, pending: &mut VecDeque<(u32, Vec<u32>, Vec<u32>)>) {
    for k in 1..a.lhs.len().min(b.lhs.len()) {
        if a.lhs[a.lhs.len() - k..] == b.lhs[..k] {
            let mut w1 = a.rhs.clone();
            w1.extend_from_slice(&b.lhs[k..]);
            let mut w2 = a.lhs[..a.lhs.len() - k].to_vec();
            w2.extend_from_slice(&b.rhs);
            pending.push_back((a.start, w1, w2));
        }
    }
}

/// Tarjan's strongly connected components (iterative), in reverse
/// topological order.
fn strongly_connected(edges: &[Vec<usize>]) -> Vec<Vec<usize>> {
    let n = edges.len();
    let mut index = vec![usize::MAX; n];
    let mut low = vec![0usize; n];
    let mut on_stack = vec![false; n];
    let mut stack = Vec::new();
    let mut components = Vec::new();
    let mut counter = 0;
    for root in 0..n {
        if index[root] != usize::MAX {
            continue;
        }
        let mut call: Vec<(usize, usize)> = vec![(root, 0)];
        index[root] = counter;
        low[root] = counter;
        counter += 1;
        stack.push(root);
        on_stack[root] = true;
        while let Some(&mut (v, ref mut i)) = call.last_mut() {
            if *i < edges[v].len() {
                let w = edges[v][*i];
                *i += 1;
                if index[w] == usize::MAX {
                    index[w] = counter;
                    low[w] = counter;
                    counter += 1;
                    stack.push(w);
                    on_stack[w] = true;
                    call.push((w, 0));
                } else if on_stack[w] {
                    low[v] = low[v].min(index[w]);
                }
            } else {
                call.pop();
                if let Some(&(u, _)) = call.last() {
                    low[u] = low[u].min(low[v]);
                }
                if low[v] == index[v] {
                    let mut component = Vec::new();
                    loop {
                        let w = stack.pop().expect("on the stack");
                        on_stack[w] = false;
                        component.push(w);
                        if w == v {
                            break;
                        }
                    }
                    components.push(component);
                }
            }
        }
    }
    components
}
