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
//! **Completion.** Equations are reduced and oriented into rules, and the
//! live rules are kept *interreduced*. A new rule's left side is a normal
//! form for the rules before it, so it contains no other left side; each
//! live rule whose left side contains the new one is deleted and returns as
//! an equation; and every right side is normalized again, which only
//! concerns the right sides containing the new left side (the others were
//! normal forms for the previous rules, so no other left side occurs in
//! them). When nothing is pending, the next live rule (in order of
//! creation) is overlapped with every earlier live rule and with itself:
//! for `l₁ = x y`, `l₂ = y z` (`y` non-empty) the critical pair
//! `(r₁ z, x r₂)` is queued, as the two rules and the length of `y`, and
//! formed from their current right sides when it is taken from the queue.
//! A queued pair one of whose rules has been deleted meanwhile is dropped:
//! completion only has to join the critical pairs of the rules that
//! persist (the usual fairness condition; a deleted rule returned as an
//! equation, and what follows from it is recovered through the rules that
//! replace it). Completion stops when every live rule has been overlapped
//! and nothing is pending, or at [`Limits::max_rules`] /
//! [`Limits::max_length`] (it need not terminate: the word problem is
//! undecidable in general).
//!
//! During completion, words are reduced with exactly the live rules. Their
//! left sides, reversed, form a trie that grows when a rule is created and
//! loses a mark when one is deleted, so nothing is rebuilt per rule.
//! Letters are read onto a stack that is irreducible before each letter is
//! pushed, so an occurrence of a left side can only be a suffix of the
//! stack, which the trie finds by reading the stack backwards. As the left
//! sides are interreduced, at most one of them is a suffix, so this is the
//! same rewriting as with the automaton of the final system (below). A
//! backward read can be as long as a left side, so once the trie has taken
//! more steps since the last change of the rules than building the
//! Aho–Corasick automaton of the live rules costs, that automaton is built
//! and used until the next change; it matches the same left side, and the
//! work between two changes stays within twice the cheaper of the two ways.
//! Reducing with a stale or larger set of rules would not make an answer
//! wrong either, as long as each rule is a consequence of the equations: it
//! would only change which rules are created and when. Either way the
//! returned system is trusted because of its certificate, not because of
//! how it was found. Since a reduced complete system for a fixed
//! reduction order is unique, the rules of a successful completion do not
//! depend on the order in which critical pairs are processed (their order
//! in [`Rewriting::rules`], by creation, does).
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
//! correspond. A node other than the root determines the object (the
//! codomain of its last letter), so the states are those nodes and the
//! pairs `(root, a)`. The graph of the states reachable from every object,
//! with its strongly connected components, is built once and shared by all
//! queries. `|C(a, b)|` is the number of walks from `(root, a)` to states at
//! `b`: infinite iff one of them passes through a cycle, and otherwise
//! counted on the acyclic graph of strongly connected components.
use crate::Limits;
use crate::error::{Error, Result};
use crate::presentation::Presentation;
use caylex_core::GroupOrder;
use caylex_core::resources::checkpoint;
use caylex_cset::Path;
use caylex_fincat::ValidatedFinCat;
use std::cmp::Ordering;
use std::collections::VecDeque;
use std::fmt;
use std::sync::{Arc, OnceLock};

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

/// The Aho–Corasick automaton of some left sides, with a complete
/// transition table.
#[derive(Clone)]
struct Automaton {
    letters: usize,
    next: Vec<u32>,
    /// The rule whose left side is a suffix of the word read, or `NONE`.
    matched: Vec<u32>,
}
impl Automaton {
    /// The automaton of the left sides `lhs`, each matched as its `rule`.
    fn build<'a>(letters: usize, left_sides: impl IntoIterator<Item = (&'a [u32], u32)>) -> Self {
        let mut next = vec![NONE; letters];
        let mut terminal = vec![NONE];
        for (lhs, rule) in left_sides {
            let mut node = ROOT as usize;
            for &a in lhs {
                let slot = node * letters + a as usize;
                if next[slot] == NONE {
                    next[slot] = u32::try_from(terminal.len()).expect("fewer than 2^32 nodes");
                    terminal.push(NONE);
                    next.extend(std::iter::repeat_n(NONE, letters));
                }
                node = next[slot] as usize;
            }
            if terminal[node] == NONE {
                terminal[node] = rule;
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

/// Buffers reused by [`reduce_into`].
#[derive(Clone, Default)]
struct Scratch {
    input: Vec<u32>,
    states: Vec<u32>,
}

/// The normal form of `word`, into `out`: letters are read onto a stack
/// with the automaton's state after each; when a left side ends on top, it
/// is popped and its right side pushed back onto the input.
fn reduce_into<'r>(
    automaton: &Automaton,
    rule: impl Fn(u32) -> &'r Rule,
    word: &[u32],
    scratch: &mut Scratch,
    out: &mut Vec<u32>,
) {
    let Scratch { input, states } = scratch;
    input.clear();
    input.extend(word.iter().rev());
    out.clear();
    states.clear();
    states.push(ROOT);
    while let Some(a) = input.pop() {
        let s = automaton.step(*states.last().expect("the root"), a);
        out.push(a);
        states.push(s);
        let r = automaton.matched[s as usize];
        if r != NONE {
            let rule = rule(r);
            out.truncate(out.len() - rule.lhs.len());
            states.truncate(states.len() - rule.lhs.len());
            input.extend(rule.rhs.iter().rev());
        }
    }
}

/// Something to join during completion.
enum Pending {
    /// An equation `(start, lhs, rhs)`.
    Equation(u32, Vec<u32>, Vec<u32>),
    /// The critical pair of rules `first` and `second` (by order of
    /// creation) whose left sides overlap in `overlap` letters: the last
    /// ones of `first`'s, the first ones of `second`'s.
    Overlap {
        first: usize,
        second: usize,
        overlap: usize,
    },
}

/// The rules of a completion in progress, by order of creation (`None`
/// once deleted), with the trie of the reversed left sides of the live
/// ones (see the module documentation).
struct Completion {
    letters: usize,
    rules: Vec<Option<Rule>>,
    live: usize,
    /// The letters of the live left sides.
    live_letters: usize,
    /// The child of trie node `u` by letter `a` at `u * letters + a`, or
    /// `NONE`; node 0 is the root. Nodes are never removed.
    child: Vec<u32>,
    /// The live rule whose reversed left side ends at each node, or
    /// `usize::MAX`.
    rule_at: Vec<usize>,
    /// The trie node of each rule's left side.
    node_of: Vec<usize>,
    /// The Aho–Corasick automaton of exactly the live left sides (matching
    /// rules by order of creation), built once the trie has taken more
    /// steps since the last change of the rules than building it costs, and
    /// dropped at the next change.
    automaton: Option<Automaton>,
    /// Trie steps since the last change of the rules.
    steps: usize,
    scratch: Scratch,
}

impl Completion {
    fn new(letters: usize) -> Self {
        Self {
            letters,
            rules: Vec::new(),
            live: 0,
            live_letters: 0,
            child: vec![NONE; letters],
            rule_at: vec![usize::MAX],
            node_of: Vec::new(),
            automaton: None,
            steps: 0,
            scratch: Scratch::default(),
        }
    }
    fn changed(&mut self) {
        self.automaton = None;
        self.steps = 0;
    }
    fn insert(&mut self, rule: Rule) -> Result<usize> {
        let serial = self.rules.len();
        let mut node = 0usize;
        for &a in rule.lhs.iter().rev() {
            let slot = node * self.letters + a as usize;
            if self.child[slot] == NONE {
                self.child[slot] = u32::try_from(self.rule_at.len())
                    .ok()
                    .filter(|&u| u != NONE)
                    .ok_or(Error::CompletionLimit { rules: self.live })?;
                self.rule_at.push(usize::MAX);
                self.child.extend(std::iter::repeat_n(NONE, self.letters));
            }
            node = self.child[slot] as usize;
        }
        self.rule_at[node] = serial;
        self.node_of.push(node);
        self.live += 1;
        self.live_letters += rule.lhs.len();
        self.rules.push(Some(rule));
        self.changed();
        Ok(serial)
    }
    fn delete(&mut self, serial: usize) -> Rule {
        let rule = self.rules[serial].take().expect("a live rule");
        self.rule_at[self.node_of[serial]] = usize::MAX;
        self.live -= 1;
        self.live_letters -= rule.lhs.len();
        self.changed();
        rule
    }
    /// The normal form of `word` for the live rules, into `out`.
    ///
    /// By the trie: after each push, the stack `out` is read backwards
    /// along the trie until a left side ends (it was irreducible before the
    /// push, so only a suffix can match, and at most one does) or no child
    /// is left. By the automaton when it is there, which matches the same
    /// left side. Both cost about the same per trie step and per entry of
    /// the automaton's table, so building the automaton only once the trie
    /// has spent as much keeps the work within twice the better of the two
    /// between changes of the rules.
    fn reduce_into(&mut self, word: &[u32], out: &mut Vec<u32>) {
        if let Some(automaton) = &self.automaton {
            let rules = &self.rules;
            let rule = |serial: u32| rules[serial as usize].as_ref().expect("a live rule");
            reduce_into(automaton, rule, word, &mut self.scratch, out);
            return;
        }
        let input = &mut self.scratch.input;
        input.clear();
        input.extend(word.iter().rev());
        out.clear();
        let mut steps = 0usize;
        while let Some(a) = input.pop() {
            out.push(a);
            let mut node = 0usize;
            for &b in out.iter().rev() {
                steps += 1;
                let next = self.child[node * self.letters + b as usize];
                if next == NONE {
                    break;
                }
                node = next as usize;
                let serial = self.rule_at[node];
                if serial != usize::MAX {
                    let rule = self.rules[serial].as_ref().expect("a live rule");
                    out.truncate(out.len() - rule.lhs.len());
                    input.extend(rule.rhs.iter().rev());
                    break;
                }
            }
        }
        self.steps = self.steps.saturating_add(steps);
        let cost = (self.live_letters + 1).saturating_mul(self.letters.max(1));
        if self.steps > cost && u32::try_from(self.rules.len()).is_ok_and(|n| n != NONE) {
            let live = self.rules.iter().enumerate().filter_map(|(serial, rule)| {
                rule.as_ref().map(|rule| (&rule.lhs[..], serial as u32))
            });
            self.automaton = Some(Automaton::build(self.letters, live));
        }
    }
}

/// The irreducible words from every object as a graph of automaton states
/// (see the module documentation), with its strongly connected components.
#[derive(Clone)]
struct WalkGraph {
    /// Automaton nodes (the offset of the root states in `index`).
    nodes: usize,
    /// The object of each state; state `a` (for every object `a`) is
    /// `(root, a)`.
    object: Vec<u32>,
    /// The state of node `u ≠ root` at `index[u]`, of `(root, a)` at
    /// `index[nodes + a]`; `NONE` if not reachable.
    index: Vec<u32>,
    /// The edges leaving state `v`: `target[start[v]..start[v + 1]]`, one per
    /// letter (so with repetitions).
    start: Vec<usize>,
    target: Vec<u32>,
    /// The same edges reversed.
    reverse_start: Vec<usize>,
    reverse_target: Vec<u32>,
    /// The strongly connected components in topological order: component
    /// `c` is `members[component_start[c]..component_start[c + 1]]`.
    component_start: Vec<usize>,
    members: Vec<u32>,
    component_of: Vec<u32>,
    /// Whether each component contains a cycle.
    cyclic: Vec<bool>,
}

impl WalkGraph {
    fn build(p: &Presentation, automaton: &Automaton) -> Self {
        let nodes = automaton.matched.len();
        let objects = p.object_count();
        let mut index = vec![NONE; nodes + objects];
        let mut node: Vec<u32> = vec![ROOT; objects];
        let mut object: Vec<u32> = (0..objects as u32).collect();
        for (a, i) in index[nodes..].iter_mut().enumerate() {
            *i = a as u32;
        }
        let mut start = vec![0usize];
        let mut target = Vec::new();
        let mut head = 0;
        while head < object.len() {
            let (u, at) = (node[head], object[head]);
            for &g in p.leaving(at) {
                let next = automaton.step(u, g);
                if automaton.matched[next as usize] != NONE {
                    continue;
                }
                let c = p.cod(g);
                let key = if next == ROOT {
                    nodes + c as usize
                } else {
                    next as usize
                };
                if index[key] == NONE {
                    index[key] = u32::try_from(object.len()).expect("fewer than 2^32 states");
                    node.push(next);
                    object.push(c);
                }
                target.push(index[key]);
            }
            start.push(target.len());
            head += 1;
        }
        let states = object.len();
        // The reverse edges, by a counting sort on the targets.
        let mut reverse_start = vec![0usize; states + 1];
        for &w in &target {
            reverse_start[w as usize + 1] += 1;
        }
        for v in 0..states {
            reverse_start[v + 1] += reverse_start[v];
        }
        let mut cursor = reverse_start.clone();
        let mut reverse_target = vec![0u32; target.len()];
        for v in 0..states {
            for &w in &target[start[v]..start[v + 1]] {
                reverse_target[cursor[w as usize]] = v as u32;
                cursor[w as usize] += 1;
            }
        }
        // Tarjan's algorithm lists components in reverse topological order.
        let components = strongly_connected(&start, &target);
        let mut component_start = Vec::with_capacity(components.len() + 1);
        let mut members = Vec::with_capacity(states);
        let mut component_of = vec![0u32; states];
        let mut cyclic = Vec::with_capacity(components.len());
        component_start.push(0);
        for (c, component) in components.iter().rev().enumerate() {
            for &v in component {
                component_of[v as usize] = c as u32;
            }
            let v = component[0] as usize;
            cyclic
                .push(component.len() > 1 || target[start[v]..start[v + 1]].contains(&(v as u32)));
            members.extend_from_slice(component);
            component_start.push(members.len());
        }
        Self {
            nodes,
            object,
            index,
            start,
            target,
            reverse_start,
            reverse_target,
            component_start,
            members,
            component_of,
            cyclic,
        }
    }
    fn edges(&self, v: u32) -> &[u32] {
        &self.target[self.start[v as usize]..self.start[v as usize + 1]]
    }
    /// The state of automaton node `node` at `object`, or `NONE`.
    fn state(&self, node: u32, object: u32) -> u32 {
        if node == ROOT {
            self.index[self.nodes + object as usize]
        } else {
            self.index[node as usize]
        }
    }
    /// The number of walks from `(root, a)` to each state (`None`:
    /// infinitely many).
    fn counts(&self, a: u32) -> Vec<Option<GroupOrder>> {
        let mut count = vec![Some(GroupOrder::zero()); self.object.len()];
        count[a as usize] = Some(GroupOrder::one());
        let nonzero = |x: &Option<GroupOrder>| x.as_ref().is_none_or(|x| !x.is_zero());
        for (c, &cyclic) in self.cyclic.iter().enumerate() {
            let members = &self.members[self.component_start[c]..self.component_start[c + 1]];
            // Components are visited in topological order, so a member's
            // count is final here. The graph is shared by all roots: a
            // component not reached from `a` has count zero and is skipped
            // (a cycle there makes no hom-set out of `a` infinite).
            if !members.iter().any(|&v| nonzero(&count[v as usize])) {
                continue;
            }
            if cyclic {
                for &v in members {
                    count[v as usize] = None;
                }
            }
            for &v in members {
                let y = count[v as usize].clone();
                for &w in self.edges(v) {
                    if self.component_of[w as usize] == c as u32 {
                        continue;
                    }
                    match (&mut count[w as usize], &y) {
                        (Some(x), Some(y)) => x.add_order(y),
                        (slot, _) => *slot = None,
                    }
                }
            }
        }
        count
    }
    /// The length of a shortest walk from each state to a state at `b`, or
    /// `NONE` if there is none.
    fn distances_to(&self, b: u32) -> Vec<u32> {
        let mut distance = vec![NONE; self.object.len()];
        let mut queue: Vec<u32> = Vec::new();
        for (v, &object) in self.object.iter().enumerate() {
            if object == b {
                distance[v] = 0;
                queue.push(v as u32);
            }
        }
        let mut head = 0;
        while head < queue.len() {
            let w = queue[head] as usize;
            head += 1;
            for &v in &self.reverse_target[self.reverse_start[w]..self.reverse_start[w + 1]] {
                if distance[v as usize] == NONE {
                    distance[v as usize] = distance[w] + 1;
                    queue.push(v);
                }
            }
        }
        distance
    }
}

/// Composites `f ; h` along a spanning tree of the morphisms out of each
/// object: `f ; h = (f ; parent(h)) · last(h)`, and `f ; id = f` at the
/// root. The values for the current `f` are memoized; a value missing from
/// the memo is computed up the tree (filling the memo on the way back), so
/// the result never depends on the order of the calls, and when the calls
/// come row by row, as `ValidatedFinCat::from_fn` makes them, each costs
/// O(1) amortized instead of the length of a word of `h`. A resource
/// checkpoint is taken at each new row; once one fails, every composite is
/// `None` and the failure is kept for [`RowMemo::finish`].
pub(crate) struct RowMemo {
    current: u32,
    epoch: u32,
    stamp: Vec<u32>,
    value: Vec<u32>,
    chain: Vec<u32>,
    interrupted: Option<caylex_core::Error>,
}
impl RowMemo {
    pub(crate) fn new(morphisms: usize) -> Self {
        Self {
            current: NONE,
            epoch: 0,
            stamp: vec![0; morphisms],
            value: vec![0; morphisms],
            chain: Vec::new(),
            interrupted: None,
        }
    }
    /// The result of `from_fn` run with this memo: a failed checkpoint
    /// takes precedence over the error it caused.
    pub(crate) fn finish<T>(self, result: caylex_fincat::Result<T>) -> Result<T> {
        match self.interrupted {
            Some(e) => Err(e.into()),
            None => Ok(result?),
        }
    }
    /// `f ; h`, given the tree (`parent[h]` is `NONE` at an identity) and
    /// `step(x, y) = x · last(y)`; `None` if a step fails.
    pub(crate) fn compose(
        &mut self,
        f: u32,
        h: u32,
        parent: &[u32],
        mut step: impl FnMut(u32, u32) -> Option<u32>,
    ) -> Option<u32> {
        if self.interrupted.is_some() {
            return None;
        }
        if f != self.current {
            if let Err(e) = checkpoint() {
                self.interrupted = Some(e);
                return None;
            }
            self.current = f;
            if self.epoch == u32::MAX {
                self.stamp.fill(0);
                self.epoch = 0;
            }
            self.epoch += 1;
        }
        self.chain.clear();
        let mut x = h;
        let mut value = loop {
            if self.stamp[x as usize] == self.epoch {
                break self.value[x as usize];
            }
            let up = parent[x as usize];
            if up == NONE {
                break f;
            }
            self.chain.push(x);
            x = up;
        };
        while let Some(y) = self.chain.pop() {
            value = step(value, y)?;
            self.stamp[y as usize] = self.epoch;
            self.value[y as usize] = value;
        }
        Some(value)
    }
}

/// The irreducible words from each object, numbered depth-first in the
/// order visited. They are prefix-closed (a prefix of an irreducible word
/// is irreducible), so they form a trie: a word other than an identity is
/// its `parent` followed by its `last` letter.
struct WordTrie {
    dom: Vec<u32>,
    cod: Vec<u32>,
    parent: Vec<u32>,
    last: Vec<u32>,
    /// Where each word's row of `act` starts; a row has one entry per
    /// generator leaving the word's end.
    row: Vec<usize>,
    /// `act[row[f] + slot[g]]` is the word of `f · g` (its normal form).
    act: Vec<u32>,
}
impl WordTrie {
    fn push(
        &mut self,
        p: &Presentation,
        (dom, cod): (u32, u32),
        (parent, last): (u32, u32),
        limit: usize,
    ) -> Result<u32> {
        let f = self.dom.len();
        let f = u32::try_from(f)
            .ok()
            .filter(|&f| f != NONE && (f as usize) < limit)
            .ok_or(Error::TooLarge(limit))?;
        self.dom.push(dom);
        self.cod.push(cod);
        self.parent.push(parent);
        self.last.push(last);
        self.row.push(self.act.len());
        self.act
            .extend(std::iter::repeat_n(NONE, p.leaving(cod).len()));
        Ok(f)
    }
    /// The word of `f`, into `out`.
    fn word_into(&self, f: u32, out: &mut Vec<u32>) {
        out.clear();
        let mut x = f;
        while self.parent[x as usize] != NONE {
            out.push(self.last[x as usize]);
            x = self.parent[x as usize];
        }
        out.reverse();
    }
}

/// A confluent, terminating rewriting system for a presentation, checked
/// by [`Rewriting::verify`].
#[derive(Clone)]
pub struct Rewriting {
    presentation: Arc<Presentation>,
    rules: Vec<Rule>,
    automaton: Automaton,
    /// Built on first use by the hom-set queries.
    graph: OnceLock<WalkGraph>,
}

impl fmt::Debug for Rewriting {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Rewriting")
            .field("rules", &self.rules.len())
            .field("letters", &self.automaton.letters)
            .finish_non_exhaustive()
    }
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
        let mut c = Completion::new(letters);
        let mut pending: VecDeque<Pending> = presentation
            .equations()
            .iter()
            .map(|(start, l, r)| Pending::Equation(*start, l.clone(), r.clone()))
            .collect();
        let mut processed = 0usize;
        let (mut w1, mut w2, mut u, mut v) = (Vec::new(), Vec::new(), Vec::new(), Vec::new());
        loop {
            checkpoint()?;
            if let Some(next) = pending.pop_front() {
                let start = match next {
                    Pending::Equation(start, l, r) => {
                        c.reduce_into(&l, &mut u);
                        c.reduce_into(&r, &mut v);
                        start
                    }
                    Pending::Overlap {
                        first,
                        second,
                        overlap: k,
                    } => {
                        let (Some(a), Some(b)) = (&c.rules[first], &c.rules[second]) else {
                            continue;
                        };
                        w1.clear();
                        w1.extend_from_slice(&a.rhs);
                        w1.extend_from_slice(&b.lhs[k..]);
                        w2.clear();
                        w2.extend_from_slice(&a.lhs[..a.lhs.len() - k]);
                        w2.extend_from_slice(&b.rhs);
                        let start = a.start;
                        c.reduce_into(&w1, &mut u);
                        c.reduce_into(&w2, &mut v);
                        start
                    }
                };
                if u == v {
                    continue;
                }
                let (lhs, rhs) = if shortlex(&u, &v) == Ordering::Greater {
                    (&u, &v)
                } else {
                    (&v, &u)
                };
                if lhs.len() > limits.max_length || c.live >= limits.max_rules {
                    return Err(Error::CompletionLimit { rules: c.live });
                }
                // Rules whose left side contains the new one return as
                // equations.
                for s in 0..c.rules.len() {
                    if c.rules[s]
                        .as_ref()
                        .is_some_and(|rule| contains(&rule.lhs, lhs))
                    {
                        let rule = c.delete(s);
                        pending.push_back(Pending::Equation(rule.start, rule.lhs, rule.rhs));
                    }
                }
                c.insert(Rule {
                    start,
                    lhs: lhs.clone(),
                    rhs: rhs.clone(),
                })?;
                // Every right side was a normal form for the rules before
                // this one (each was normalized when the last rule came, and
                // deleting rules keeps it so), so only those that contain
                // the new left side can be reducible now; the new rule's own
                // right side cannot contain its left side, being smaller in
                // shortlex. Normalizing just those leaves every right side as
                // normalizing all of them would.
                for s in 0..c.rules.len() {
                    let Some(rule) = &c.rules[s] else {
                        continue;
                    };
                    if contains(&rule.rhs, lhs) {
                        w2.clone_from(&rule.rhs);
                        c.reduce_into(&w2, &mut w1);
                        if let Some(rule) = &mut c.rules[s] {
                            rule.rhs.clone_from(&w1);
                        }
                    }
                }
                continue;
            }
            // Overlap the next live rule with every earlier live one and
            // itself.
            while c.rules.get(processed).is_some_and(Option::is_none) {
                processed += 1;
            }
            let Some(Some(a)) = c.rules.get(processed) else {
                break;
            };
            let t = processed;
            for (j, b) in c.rules[..=t].iter().enumerate() {
                if let Some(b) = b {
                    overlaps((t, a), (j, b), &mut pending);
                    if j != t {
                        overlaps((j, b), (t, a), &mut pending);
                    }
                }
            }
            processed = t + 1;
        }
        let rules: Vec<Rule> = c.rules.into_iter().flatten().collect();
        let left_sides = rules.iter().enumerate().map(|(i, rule)| {
            let i = u32::try_from(i).expect("fewer than 2^32 rules");
            (&rule.lhs[..], i)
        });
        let system = Self {
            automaton: Automaton::build(letters, left_sides),
            presentation,
            rules,
            graph: OnceLock::new(),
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
        let mut out = Vec::with_capacity(word.len());
        self.reduce_into(word, &mut Scratch::default(), &mut out);
        out
    }
    /// The normal form of a path.
    pub fn normal_form(&self, path: &Path) -> Result<Path> {
        let (start, letters) = self.presentation.letters(path)?;
        Ok(self
            .presentation
            .path_unchecked(start, &self.reduce(&letters)))
    }
    /// Whether two paths are equal in the presented category.
    pub fn equal(&self, a: &Path, b: &Path) -> Result<bool> {
        let p = &self.presentation;
        let ((sa, la, ea), (sb, lb, eb)) = (p.checked(a)?, p.checked(b)?);
        Ok(sa == sb && ea == eb && self.reduce(&la) == self.reduce(&lb))
    }

    fn reduce_into(&self, word: &[u32], scratch: &mut Scratch, out: &mut Vec<u32>) {
        let rule = |r: u32| &self.rules[r as usize];
        reduce_into(&self.automaton, rule, word, scratch, out);
    }
    /// Whether `w1` and `w2` have the same normal form.
    fn joinable(
        &self,
        w1: &[u32],
        w2: &[u32],
        scratch: &mut Scratch,
        (n1, n2): (&mut Vec<u32>, &mut Vec<u32>),
    ) -> bool {
        self.reduce_into(w1, scratch, n1);
        self.reduce_into(w2, scratch, n2);
        n1 == n2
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
        let mut scratch = Scratch::default();
        let (mut w1, mut w2, mut n1, mut n2) = (Vec::new(), Vec::new(), Vec::new(), Vec::new());
        for (i, a) in self.rules.iter().enumerate() {
            checkpoint()?;
            for (j, b) in self.rules.iter().enumerate() {
                // Proper overlaps: a = x y, b = y z.
                for k in 1..a.lhs.len().min(b.lhs.len()) {
                    if a.lhs[a.lhs.len() - k..] == b.lhs[..k] {
                        w1.clear();
                        w1.extend_from_slice(&a.rhs);
                        w1.extend_from_slice(&b.lhs[k..]);
                        w2.clear();
                        w2.extend_from_slice(&a.lhs[..a.lhs.len() - k]);
                        w2.extend_from_slice(&b.rhs);
                        if !self.joinable(&w1, &w2, &mut scratch, (&mut n1, &mut n2)) {
                            let mut word = a.lhs.clone();
                            word.extend_from_slice(&b.lhs[k..]);
                            return Err(Error::NotConfluent { word });
                        }
                    }
                }
                // Inclusions: a = x b z. A system from `complete` is
                // interreduced, so there are none; they are still checked,
                // since the certificate must not assume what it is there to
                // establish.
                if i != j && b.lhs.len() <= a.lhs.len() {
                    for at in 0..=a.lhs.len() - b.lhs.len() {
                        if a.lhs[at..at + b.lhs.len()] == b.lhs[..] {
                            w2.clear();
                            w2.extend_from_slice(&a.lhs[..at]);
                            w2.extend_from_slice(&b.rhs);
                            w2.extend_from_slice(&a.lhs[at + b.lhs.len()..]);
                            if !self.joinable(&a.rhs, &w2, &mut scratch, (&mut n1, &mut n2)) {
                                return Err(Error::NotConfluent {
                                    word: a.lhs.clone(),
                                });
                            }
                        }
                    }
                }
            }
        }
        for (_, l, r) in p.equations() {
            if !self.joinable(l, r, &mut scratch, (&mut n1, &mut n2)) {
                return Err(Error::NotConfluent { word: l.clone() });
            }
        }
        Ok(())
    }

    fn graph(&self) -> &WalkGraph {
        self.graph
            .get_or_init(|| WalkGraph::build(&self.presentation, &self.automaton))
    }
    fn check_object(&self, a: u32) -> Result<()> {
        if (a as usize) < self.presentation.object_count() {
            Ok(())
        } else {
            Err(Error::InvalidPath)
        }
    }

    /// `|C(a, b)|`, or [`Error::InvalidPath`] if `a` or `b` is not an
    /// object. To ask for every `b`, [`Self::hom_sizes`] answers at once.
    pub fn hom_size(&self, a: u32, b: u32) -> Result<HomSize> {
        self.check_object(b)?;
        Ok(self.hom_sizes(a)?.swap_remove(b as usize))
    }
    /// `|C(a, b)|` for every object `b`, from one count of the irreducible
    /// walks out of `a` on the shared walk graph (a state reached through a
    /// cycle is reached by infinitely many words, of pairwise different
    /// lengths; the others by the number counted along the acyclic part),
    /// or [`Error::InvalidPath`] if `a` is not an object.
    pub fn hom_sizes(&self, a: u32) -> Result<Vec<HomSize>> {
        self.check_object(a)?;
        let graph = self.graph();
        let count = graph.counts(a);
        let mut sizes = vec![HomSize::Finite(GroupOrder::zero()); self.presentation.object_count()];
        for (&object, x) in graph.object.iter().zip(&count) {
            let size = &mut sizes[object as usize];
            match (&mut *size, x) {
                (HomSize::Finite(total), Some(x)) => total.add_order(x),
                (_, None) => *size = HomSize::Infinite,
                (HomSize::Infinite, Some(_)) => {}
            }
        }
        Ok(sizes)
    }
    /// Whether every hom-set is finite: the walk graph, which holds the
    /// states reachable from every object, has no cycle.
    #[must_use]
    pub fn is_finite(&self) -> bool {
        !self.graph().cyclic.contains(&true)
    }

    /// The morphisms `a → b` given by words of length at most `max_length`,
    /// as normal forms in shortlex order, or [`Error::TooLarge`] if there
    /// are more than `limit` of them ([`Error::InvalidPath`] if `a` or `b`
    /// is not an object).
    ///
    /// The irreducible words from `a` are searched breadth-first, keeping
    /// only those that the walk graph extends to `b` within `max_length`
    /// letters. So every word kept is a prefix of one of these morphisms,
    /// and the words kept of one length are prefixes of pairwise different
    /// ones, none shorter than that length: a length with more words than
    /// `limit` minus the morphisms already found fails at once, so at most
    /// `limit + 1` words of each length are held, whatever `max_length`.
    pub fn morphisms(&self, a: u32, b: u32, max_length: usize, limit: usize) -> Result<Vec<Path>> {
        self.check_object(a)?;
        self.check_object(b)?;
        let p = &self.presentation;
        let graph = self.graph();
        let distance = graph.distances_to(b);
        let fits = |length: usize, state: u32| {
            let d = distance[state as usize];
            d != NONE && (d as usize) <= max_length.saturating_sub(length) && length <= max_length
        };
        // The words kept, as (automaton node, state, parent, last letter).
        let (mut node, mut state, mut parent, mut last) =
            (Vec::new(), Vec::new(), Vec::new(), Vec::new());
        if fits(0, a) {
            node.push(ROOT);
            state.push(a);
            parent.push(usize::MAX);
            last.push(NONE);
        }
        let mut found: Vec<usize> = Vec::new();
        let (mut level, mut length) = (0..node.len(), 0usize);
        while !level.is_empty() {
            if found.len().saturating_add(level.len()) > limit {
                return Err(Error::TooLarge(limit));
            }
            found.extend(
                level
                    .clone()
                    .filter(|&w| graph.object[state[w] as usize] == b),
            );
            let end = node.len();
            for w in level {
                checkpoint()?;
                for &g in p.leaving(graph.object[state[w] as usize]) {
                    let next = self.automaton.step(node[w], g);
                    if self.automaton.matched[next as usize] != NONE {
                        continue;
                    }
                    let s = graph.state(next, p.cod(g));
                    if fits(length + 1, s) {
                        node.push(next);
                        state.push(s);
                        parent.push(w);
                        last.push(g);
                    }
                }
            }
            level = end..node.len();
            length += 1;
        }
        let mut word = Vec::new();
        Ok(found
            .iter()
            .map(|&w| {
                word.clear();
                let mut x = w;
                while parent[x] != usize::MAX {
                    word.push(last[x]);
                    x = parent[x];
                }
                word.reverse();
                p.path_unchecked(a, &word)
            })
            .collect())
    }

    /// The presented category as a finite category, with the normal form
    /// behind each morphism, if it is finite with at most `limit`
    /// morphisms, and the axioms checked again by `ValidatedFinCat::from_fn`.
    ///
    /// The morphisms are the irreducible words, numbered depth-first from
    /// each object; they form a trie (prefixes of irreducible words are
    /// irreducible). The right action
    /// `f · g` of each generator is tabulated once: when the word `f g` is
    /// irreducible it is a child in the trie, recorded during the search;
    /// otherwise it is reduced once and its normal form, an irreducible word
    /// from the same object, is followed down the trie. Composition: the
    /// morphism of a word is the composite of its letters, so
    /// `f ; h = (f ; parent(h)) · last(h)`, memoized row by row (a value
    /// missing from the memo is computed up the trie, so the result does not
    /// depend on the order in which `from_fn` asks).
    pub fn to_fincat(&self, limit: usize) -> Result<(ValidatedFinCat, Vec<Path>)> {
        if !self.is_finite() {
            return Err(Error::Infinite);
        }
        let p = &self.presentation;
        let mut slot = vec![0usize; p.generator_count()];
        for a in 0..p.object_count() as u32 {
            for (i, &g) in p.leaving(a).iter().enumerate() {
                slot[g as usize] = i;
            }
        }
        let mut trie = WordTrie {
            dom: Vec::new(),
            cod: Vec::new(),
            parent: Vec::new(),
            last: Vec::new(),
            row: Vec::new(),
            act: Vec::new(),
        };
        let mut identity = Vec::with_capacity(p.object_count());
        for a in 0..p.object_count() as u32 {
            let id = trie.push(p, (a, a), (NONE, NONE), limit)?;
            identity.push(id);
            // Depth-first with an explicit stack of (word, automaton node,
            // next generator position).
            let mut stack: Vec<(u32, u32, usize)> = vec![(id, ROOT, 0)];
            while let Some(&mut (f, node, ref mut position)) = stack.last_mut() {
                let leaving = p.leaving(trie.cod[f as usize]);
                if *position == leaving.len() {
                    stack.pop();
                    continue;
                }
                let g = leaving[*position];
                *position += 1;
                let next = self.automaton.step(node, g);
                if self.automaton.matched[next as usize] != NONE {
                    continue;
                }
                checkpoint()?;
                let h = trie.push(p, (a, p.cod(g)), (f, g), limit)?;
                trie.act[trie.row[f as usize] + slot[g as usize]] = h;
                stack.push((h, next, 0));
            }
        }
        let rejected = || Error::CertificateRejected("a normal form");
        let mut scratch = Scratch::default();
        let (mut word, mut normal) = (Vec::new(), Vec::new());
        for f in 0..trie.dom.len() {
            let leaving = p.leaving(trie.cod[f]);
            let row = trie.row[f];
            if trie.act[row..row + leaving.len()]
                .iter()
                .all(|&x| x != NONE)
            {
                continue;
            }
            checkpoint()?;
            trie.word_into(f as u32, &mut word);
            for (i, &g) in leaving.iter().enumerate() {
                if trie.act[row + i] != NONE {
                    continue;
                }
                word.push(g);
                self.reduce_into(&word, &mut scratch, &mut normal);
                word.pop();
                let mut x = identity[trie.dom[f] as usize];
                for &h in &normal {
                    let y = trie.act[trie.row[x as usize] + slot[h as usize]];
                    // A child in the trie: the normal form is irreducible.
                    if y == NONE || trie.parent[y as usize] != x || trie.last[y as usize] != h {
                        return Err(rejected());
                    }
                    x = y;
                }
                trie.act[row + i] = x;
            }
        }
        let paths = (0..trie.dom.len() as u32)
            .map(|f| {
                trie.word_into(f, &mut word);
                p.path_unchecked(trie.dom[f as usize], &word)
            })
            .collect();
        let WordTrie {
            dom,
            cod,
            parent,
            last,
            row,
            act,
        } = trie;
        let mut memo = RowMemo::new(dom.len());
        let category = ValidatedFinCat::from_fn(p.object_count(), dom, cod, identity, |f, h| {
            memo.compose(f, h, &parent, |x, y| {
                let g = last[y as usize];
                act.get(row[x as usize] + slot[g as usize])
                    .copied()
                    .filter(|&z| z != NONE)
            })
        });
        Ok((memo.finish(category)?, paths))
    }
}

/// The critical pairs of the proper overlaps of rule `a` followed by rule
/// `b` (each with its order of creation).
fn overlaps((i, a): (usize, &Rule), (j, b): (usize, &Rule), pending: &mut VecDeque<Pending>) {
    for k in 1..a.lhs.len().min(b.lhs.len()) {
        if a.lhs[a.lhs.len() - k..] == b.lhs[..k] {
            pending.push_back(Pending::Overlap {
                first: i,
                second: j,
                overlap: k,
            });
        }
    }
}

/// Tarjan's strongly connected components (iterative) of the graph with
/// edges `target[start[v]..start[v + 1]]` out of `v`, in reverse
/// topological order.
fn strongly_connected(start: &[usize], target: &[u32]) -> Vec<Vec<u32>> {
    let n = start.len() - 1;
    let mut index = vec![usize::MAX; n];
    let mut low = vec![0usize; n];
    let mut on_stack = vec![false; n];
    let mut stack: Vec<u32> = Vec::new();
    let mut components = Vec::new();
    let mut counter = 0;
    for root in 0..n {
        if index[root] != usize::MAX {
            continue;
        }
        let mut call: Vec<(usize, usize)> = vec![(root, start[root])];
        index[root] = counter;
        low[root] = counter;
        counter += 1;
        stack.push(root as u32);
        on_stack[root] = true;
        while let Some(&mut (v, ref mut i)) = call.last_mut() {
            if *i < start[v + 1] {
                let w = target[*i] as usize;
                *i += 1;
                if index[w] == usize::MAX {
                    index[w] = counter;
                    low[w] = counter;
                    counter += 1;
                    stack.push(w as u32);
                    on_stack[w] = true;
                    call.push((w, start[w]));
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
                        on_stack[w as usize] = false;
                        component.push(w);
                        if w as usize == v {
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
