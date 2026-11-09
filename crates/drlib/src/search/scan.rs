//! Exhaustive scans (port of `drlib/lib/scan.g`, `drfilter.c`, `drgeng.c`).
//!
//! A scan decides, for every candidate host `B`, whether `B` realizes some type
//! of the probe, and records each realized type with witnesses.  Only connected
//! hosts need be examined: a connected component of a realization is itself a
//! realization of the same type (for disconnected probes the argument is applied
//! to complements, so connectivity of `B` is still the relevant restriction in
//! drlib's convention).
//!
//! `filter` implements the cheap necessary conditions of drcore.h that precede
//! the exact test, in increasing cost:
//!   (0) at most `M` distinct degrees;
//!   (1) the 1-WL colour refinement has at most `M` colours;
//!   (2) every vertex lies in an induced copy (C1; skipped when C1 is not required);
//!   (3) re-colouring by per-position-orbit copy counts still has at most `M` colours.
//! Here `M = k` (or the largest number of blocks among the target types).
//! All conditions follow from `|orbits of Aut(B)| = |pi| <= M` for a realization.

use std::collections::HashMap;
use std::io::{BufRead, BufReader};
use std::process::{Command, Stdio};
use std::sync::Mutex;

use anyhow::{Context, Result, ensure};

use super::analyse::{AnalyseOpts, analyse};
use super::aut::{automorphism_group, canonical_code};
use super::copies::{Probe, all_copies, rooted_embeddings};
use super::graph::Graph;
use super::tuple_orbits::TupleOrbits;
use super::types::{Mode, Type, h_type_key, type_key};

#[derive(Clone)]
pub struct ScanOpts {
    pub mode: Mode,
    pub jobs: usize,
    pub max_witness: usize,
    pub filter: bool,
    /// Only record realizations of these types.
    pub targets: Option<Vec<Type>>,
}

impl Default for ScanOpts {
    fn default() -> Self {
        ScanOpts {
            mode: Mode::Dr1Plus,
            jobs: std::thread::available_parallelism().map_or(1, |n| n.get()),
            max_witness: 3,
            filter: true,
            targets: None,
        }
    }
}

#[derive(Clone, Debug)]
pub struct ScanEntry {
    pub ty: Type,
    pub count: u64,
    pub witnesses: Vec<String>,
}

#[derive(Clone, Debug, Default)]
pub struct ScanStats {
    pub read: u64,
    pub rejected_degrees: u64,
    pub rejected_wl: u64,
    pub rejected_no_cover: u64,
    pub rejected_profile: u64,
    /// Rejected because the colours contradict every target's `pi`.
    pub rejected_target: u64,
    pub exact_tests: u64,
    pub realizations: u64,
}

#[derive(Default)]
pub struct ScanResult {
    /// Realized types keyed by canonical key (mode-dependent).
    pub entries: HashMap<String, ScanEntry>,
    pub stats: ScanStats,
}

impl ScanResult {
    fn merge(&mut self, other: ScanResult, max_witness: usize) {
        for (k, e) in other.entries {
            match self.entries.get_mut(&k) {
                None => {
                    self.entries.insert(k, e);
                }
                Some(m) => {
                    m.count += e.count;
                    for w in e.witnesses {
                        if m.witnesses.len() < max_witness && !m.witnesses.contains(&w) {
                            m.witnesses.push(w);
                        }
                    }
                }
            }
        }
        let (a, b) = (&mut self.stats, other.stats);
        a.read += b.read;
        a.rejected_degrees += b.rejected_degrees;
        a.rejected_wl += b.rejected_wl;
        a.rejected_no_cover += b.rejected_no_cover;
        a.rejected_profile += b.rejected_profile;
        a.rejected_target += b.rejected_target;
        a.exact_tests += b.exact_tests;
        a.realizations += b.realizations;
    }
    /// Entries sorted by key for stable output.
    pub fn sorted(&self) -> Vec<(&String, &ScanEntry)> {
        let mut v: Vec<_> = self.entries.iter().collect();
        v.sort_by(|a, b| a.0.cmp(b.0));
        v
    }
}

/// Number of colours of the 1-WL refinement started from degrees, stopping
/// once it exceeds `cap`.  Returns the final colours when within the cap.
pub fn wl_colors(g: &Graph, start: Option<&[u64]>, cap: usize) -> Option<Vec<u32>> {
    let n = g.n();
    let init: Vec<u64> = match start {
        Some(s) => s.to_vec(),
        None => g.degrees().iter().map(|&d| d as u64).collect(),
    };
    let mut vals = init.clone();
    vals.sort_unstable();
    vals.dedup();
    let mut col: Vec<u32> = init
        .iter()
        .map(|x| vals.binary_search(x).unwrap() as u32)
        .collect();
    let mut ncol = vals.len();
    if ncol > cap {
        return None;
    }
    loop {
        let mut sigs: Vec<(Vec<u32>, usize)> = (0..n)
            .map(|v| {
                let mut s = Vec::with_capacity(1 + g.degree(v));
                s.push(col[v]);
                s.extend(g.neighbors(v).map(|u| col[u]));
                s[1..].sort_unstable();
                (s, v)
            })
            .collect();
        sigs.sort_unstable();
        let mut rank = 0u32;
        let mut newcol = vec![0u32; n];
        for i in 0..n {
            if i > 0 && sigs[i].0 != sigs[i - 1].0 {
                rank += 1;
            }
            newcol[sigs[i].1] = rank;
        }
        let nn = rank as usize + 1;
        col = newcol;
        if nn > cap {
            return None;
        }
        if nn == ncol {
            return Some(col);
        }
        ncol = nn;
    }
}

pub(crate) enum Verdict {
    Pass,
    Degrees,
    Wl,
    NoCover,
    Profile,
    Target,
}

/// Necessary conditions (0)-(3); `bw` is the working graph of the host.
pub(crate) fn filter(
    p: &Probe,
    bw: &Graph,
    m: usize,
    need_c1: bool,
    targets: Option<&[Type]>,
) -> Verdict {
    let degs = bw.degrees();
    let mut ds = degs.clone();
    ds.sort_unstable();
    ds.dedup();
    if ds.len() > m {
        return Verdict::Degrees;
    }
    let Some(col) = wl_colors(bw, None, m) else {
        return Verdict::Wl;
    };
    // (2)-(3) per-position-orbit embedding counts through each vertex, checking (C1) in one pass
    let orbits = p.aut.orbits();
    let mut sig = Vec::with_capacity(bw.n());
    for v in 0..bw.n() {
        let mut h = col[v] as u64 + 1;
        let mut any_copy = false;
        for (plan, wt) in &p.plans {
            let c = rooted_embeddings(bw, plan, v, 0, false).0 as u64;
            if c > 0 {
                any_copy = true;
            }
            h = h.wrapping_mul(0x9E3779B97F4A7C15).rotate_left(17)
                ^ (c.wrapping_mul(*wt as u64 + 1));
        }
        if need_c1 && !any_copy {
            return Verdict::NoCover;
        }
        sig.push(h);
    }
    let Some(col) = wl_colors(bw, Some(&sig), m) else {
        return Verdict::Profile;
    };
    // (4) drcore.h stages on the copies, with the refined (Aut(B)-invariant) colours:
    //  (a) one copy meets every colour of a covered vertex (all copies are equivalent under (T)),
    //  (b) all copies have the same colour profile (sorted colours per Aut(Y)-position orbit),
    //  (c) a target's pi must be compatible: positions in one block carry one colour.
    if col.iter().all(|&c| c == col[0]) && targets.is_none() {
        return Verdict::Pass;
    }
    let copies = all_copies(p, bw);
    let Some((_, f0)) = copies.first() else {
        return Verdict::NoCover;
    };
    let mut covered = vec![false; bw.n()];
    for (set, _) in &copies {
        for &v in set {
            covered[v] = true;
        }
    }
    let mut cov_cols: Vec<u32> = (0..bw.n())
        .filter(|&v| covered[v])
        .map(|v| col[v])
        .collect();
    cov_cols.sort_unstable();
    cov_cols.dedup();
    let mut f0_cols: Vec<u32> = f0.iter().map(|&v| col[v]).collect();
    f0_cols.sort_unstable();
    f0_cols.dedup();
    if f0_cols != cov_cols {
        return Verdict::Profile;
    }
    let profile = |f: &[usize]| -> Vec<Vec<u32>> {
        orbits
            .iter()
            .map(|o| {
                let mut c: Vec<u32> = o.iter().map(|&y| col[f[y]]).collect();
                c.sort_unstable();
                c
            })
            .collect()
    };
    let p0 = profile(f0);
    if copies.iter().any(|(_, f)| profile(f) != p0) {
        return Verdict::Profile;
    }
    if let (Some(ts), Some(auts)) = (targets, p.aut_elems.as_ref()) {
        let ok = ts.iter().any(|t| {
            auts.iter().any(|a| {
                // the conjugate pi^a: y and z share a block iff a(y) and a(z) do in pi
                (0..p.k).all(|y| {
                    (0..y).all(|z| {
                        t.pi[a[y] as usize] != t.pi[a[z] as usize] || col[f0[y]] == col[f0[z]]
                    })
                })
            })
        });
        if !ok {
            return Verdict::Target;
        }
    }
    Verdict::Pass
}

fn target_keys(p: &Probe, ts: &[Type], mode: Mode) -> Result<Vec<String>> {
    ts.iter()
        .map(|t| {
            if mode.match_pi() {
                type_key(p, t)
            } else {
                h_type_key(p, &t.h)
            }
        })
        .collect()
}

/// Number of distinct vertex degrees of a graph6 string with at most 64
/// vertices, computed straight from the bit stream (no allocation).  `None`
/// if the string is not a short graph6 graph.
pub fn degree_kinds_g6(line: &[u8]) -> Option<usize> {
    let n = (*line.first()?).checked_sub(63)? as usize;
    if n > 62 || line.len() < 1 + (n * n.saturating_sub(1) / 2).div_ceil(6) {
        return None;
    }
    let mut deg = [0u8; 64];
    let (mut p, mut bit, mut x) = (1usize, 6, 0u8);
    for j in 1..n {
        for i in 0..j {
            if bit == 6 {
                x = line[p].wrapping_sub(63);
                p += 1;
                bit = 0;
            }
            if x >> (5 - bit) & 1 == 1 {
                deg[i] += 1;
                deg[j] += 1;
            }
            bit += 1;
        }
    }
    let mut seen = 0u64;
    for &d in &deg[..n] {
        seen |= 1u64 << d;
    }
    Some(seen.count_ones() as usize)
}

fn process_line(
    p: &Probe,
    line: &str,
    opts: &ScanOpts,
    tkeys: &Option<Vec<String>>,
    m: usize,
    out: &mut ScanResult,
) -> Result<()> {
    caylex_core::resources::checkpoint()?;
    out.stats.read += 1;
    if opts.filter {
        if let Some(kinds) = degree_kinds_g6(line.trim_end().as_bytes()) {
            if kinds > m {
                out.stats.rejected_degrees += 1;
                return Ok(());
            }
        }
    }
    let b = Graph::from_graph6(line)?;
    let bw = p.work_graph(&b);
    if opts.filter {
        let tg = if opts.mode.match_pi() {
            opts.targets.as_deref()
        } else {
            None
        };
        match filter(p, &bw, m, opts.mode.c1(), tg) {
            Verdict::Pass => {}
            Verdict::Degrees => {
                out.stats.rejected_degrees += 1;
                return Ok(());
            }
            Verdict::Wl => {
                out.stats.rejected_wl += 1;
                return Ok(());
            }
            Verdict::NoCover => {
                out.stats.rejected_no_cover += 1;
                return Ok(());
            }
            Verdict::Profile => {
                out.stats.rejected_profile += 1;
                return Ok(());
            }
            Verdict::Target => {
                out.stats.rejected_target += 1;
                return Ok(());
            }
        }
    }
    out.stats.exact_tests += 1;
    let an = analyse(p, &b, &AnalyseOpts::default());
    if !an.realization(opts.mode) {
        return Ok(());
    }
    let ty = an.ty.clone().unwrap();
    let key = if opts.mode.match_pi() {
        type_key(p, &ty)?
    } else {
        h_type_key(p, &ty.h)?
    };
    if let Some(tk) = tkeys {
        if !tk.contains(&key) {
            return Ok(());
        }
    }
    out.stats.realizations += 1;
    let e = out.entries.entry(key).or_insert_with(|| ScanEntry {
        ty,
        count: 0,
        witnesses: vec![],
    });
    e.count += 1;
    if e.witnesses.len() < opts.max_witness {
        e.witnesses.push(line.trim().to_string());
    }
    Ok(())
}

fn process(
    p: &Probe,
    lines: &[String],
    opts: &ScanOpts,
    tkeys: &Option<Vec<String>>,
    m: usize,
    out: &mut ScanResult,
) -> Result<()> {
    for line in lines {
        process_line(p, line, opts, tkeys, m, out)?;
    }
    Ok(())
}

fn scan_setup(p: &Probe, opts: &ScanOpts) -> Result<(Option<Vec<String>>, usize)> {
    let tkeys = match &opts.targets {
        Some(ts) => Some(target_keys(p, ts, opts.mode)?),
        None => None,
    };
    let m = match &opts.targets {
        Some(ts) => ts
            .iter()
            .map(|t| t.blocks().len())
            .max()
            .unwrap_or(0)
            .max(1),
        None => p.k,
    };
    Ok((tkeys, m))
}

/// `DR_DegreeRange`: degrees `(lo, hi)` a realization on `n` vertices can have
/// in the working graph.  Under (C1) every vertex is `f(y)` for a copy `f`,
/// so `deg_Yw(y) <= deg(v) <= deg_Yw(y) + n - k`; with targets matching `pi`
/// the bound holds per block (all vertices over one block form one orbit).
/// Without (C1) nothing is known: `(0, n - 1)`.
pub fn degree_range(p: &Probe, n: usize, targets: Option<&[Type]>, mode: Mode) -> (usize, usize) {
    if !mode.c1() || n == 0 {
        return (0, n.saturating_sub(1));
    }
    let deg = p.yw.degrees();
    let k = p.k;
    let (lo, hi) = match targets {
        Some(ts) if mode.match_pi() && !ts.is_empty() => {
            let (mut lo, mut hi) = (usize::MAX, 0);
            for t in ts {
                for b in t.blocks() {
                    lo = lo.min(b.iter().map(|&y| deg[y]).max().unwrap());
                    hi = hi.max(b.iter().map(|&y| deg[y]).min().unwrap() + n - k);
                }
            }
            (lo, hi)
        }
        _ => (
            *deg.iter().min().unwrap(),
            deg.iter().max().unwrap() + n - k,
        ),
    };
    (lo, hi.min(n - 1))
}

/// `geng -d/-D` arguments for [`degree_range`] (degrees of the host itself:
/// complemented when the probe is searched in complements).
fn geng_degree_args(p: &Probe, n: usize, opts: &ScanOpts) -> Vec<String> {
    let (lo, hi) = degree_range(p, n, opts.targets.as_deref(), opts.mode);
    if lo > hi {
        return vec![];
    }
    let (lo, hi) = if p.comp {
        (n - 1 - hi, n - 1 - lo)
    } else {
        (lo, hi)
    };
    vec![format!("-d{lo}"), format!("-D{hi}")]
}

/// Run one `geng` process per worker (`res/mod` splitting, as drlib does) and
/// process each stream in its own thread: generation, parsing and filtering all
/// run in parallel with no shared queue.
pub fn scan_geng(p: &Probe, geng: &str, n: usize, opts: &ScanOpts) -> Result<ScanResult> {
    let resources = caylex_core::ResourceContext::capture();
    crate::resource_work(&resources, || {
        ensure!(
            n >= p.k,
            "host order {n} is smaller than the probe order {}",
            p.k
        );
        let (tkeys, m) = scan_setup(p, opts)?;
        let jobs = opts.jobs.max(1);
        let (lo, hi) = degree_range(p, n, opts.targets.as_deref(), opts.mode);
        if lo > hi {
            return Ok(ScanResult::default());
        }
        let dargs = geng_degree_args(p, n, opts);
        let total = Mutex::new(ScanResult::default());
        let err: Mutex<Option<anyhow::Error>> = Mutex::new(None);
        let inherited = &resources;
        std::thread::scope(|s| {
            for r in 0..jobs {
                let (tkeys, total, err, dargs) = (&tkeys, &total, &err, &dargs);
                s.spawn(move || {
                    let run = || -> Result<ScanResult> {
                        let mut child = crate::OwnedChild(
                            Command::new(geng)
                                .args(["-c", "-q"])
                                .args(dargs)
                                .arg(n.to_string())
                                .arg(format!("{r}/{jobs}"))
                                .stdout(Stdio::piped())
                                .stderr(Stdio::null())
                                .spawn()
                                .with_context(|| format!("cannot run {geng}"))?,
                        );
                        let mut rd = BufReader::with_capacity(
                            1 << 20,
                            child.stdout.take().context("no stdout")?,
                        );
                        let mut local = ScanResult::default();
                        let mut line = String::new();
                        loop {
                            line.clear();
                            if rd.read_line(&mut line)? == 0 {
                                break;
                            }
                            process_line(p, &line, opts, tkeys, m, &mut local)?;
                        }
                        child.wait()?;
                        Ok(local)
                    };
                    match crate::resource_work(inherited, run) {
                        Ok(local) => total.lock().unwrap().merge(local, opts.max_witness),
                        Err(e) => *err.lock().unwrap() = Some(e),
                    }
                });
            }
        });
        if let Some(e) = err.into_inner().unwrap() {
            return Err(e);
        }
        Ok(total.into_inner().unwrap())
    })
}

/// Scan a stream of graph6 hosts in parallel.
pub fn scan_stream<I>(p: &Probe, graphs: I, opts: &ScanOpts) -> Result<ScanResult>
where
    I: Iterator<Item = String> + Send,
{
    let resources = caylex_core::ResourceContext::capture();
    crate::resource_work(&resources, || {
        let (tkeys, m) = scan_setup(p, opts)?;
        let source = Mutex::new(graphs);
        let total = Mutex::new(ScanResult::default());
        let err: Mutex<Option<anyhow::Error>> = Mutex::new(None);
        let inherited = &resources;
        std::thread::scope(|s| {
            for _ in 0..opts.jobs.max(1) {
                s.spawn(|| {
                    let run = || -> Result<()> {
                        let mut local = ScanResult::default();
                        loop {
                            caylex_core::resources::checkpoint()?;
                            let batch: Vec<String> = {
                                let mut it = source.lock().unwrap();
                                it.by_ref().take(128).collect()
                            };
                            if batch.is_empty() {
                                break;
                            }
                            process(p, &batch, opts, &tkeys, m, &mut local)?;
                        }
                        total.lock().unwrap().merge(local, opts.max_witness);
                        Ok(())
                    };
                    if let Err(error) = crate::resource_work(inherited, run) {
                        *err.lock().unwrap() = Some(error);
                    }
                });
            }
        });
        if let Some(e) = err.into_inner().unwrap() {
            return Err(e);
        }
        Ok(total.into_inner().unwrap())
    })
}

/// Native generation of all connected graphs on `n` vertices (isomorphism-free),
/// by adding one vertex to each connected graph on `n-1` vertices and
/// deduplicating by canonical form.  Practical up to `n = 8` or `9`; use
/// [`geng_source`] for larger `n`.
pub fn connected_graphs(n: usize) -> Vec<Graph> {
    if n == 0 {
        return Vec::new();
    }
    let mut cur = vec![Graph::empty(1)];
    for size in 2..=n {
        let prev = size - 1;
        let mut seen = std::collections::HashSet::new();
        let mut next = Vec::new();
        let mut masks = Vec::new();
        for g in &cur {
            let base_edges = g.edges();
            masks.clear();
            let aut = automorphism_group(g, None);
            if aut.order() == 1 {
                masks.extend(1u64..(1u64 << prev));
            } else {
                let to = TupleOrbits::with_order(prev, aut.generators().to_vec(), aut.order());
                fn collect_masks(
                    prev: usize,
                    to: &TupleOrbits,
                    id: usize,
                    next_v: usize,
                    mask: u64,
                    out: &mut Vec<u64>,
                ) {
                    if mask != 0 {
                        out.push(mask);
                    }
                    for v in next_v..prev {
                        if to.min_at(id, v) != v as u32 {
                            continue;
                        }
                        let cid = if v + 1 < prev {
                            to.child(id, v as u32)
                        } else {
                            id
                        };
                        collect_masks(prev, to, cid, v + 1, mask | (1u64 << v), out);
                    }
                }
                collect_masks(prev, &to, 0, 0, 0, &mut masks);
            }
            for &mask in &masks {
                let mut h = Graph::empty(size);
                for &(a, b) in &base_edges {
                    h.add_edge(a, b);
                }
                let mut tmp = mask;
                while tmp != 0 {
                    let v = tmp.trailing_zeros() as usize;
                    tmp &= tmp - 1;
                    h.add_edge(v, size - 1);
                }
                let (code, lab) = canonical_code(&h);
                if seen.insert(code) {
                    next.push(h.relabel(&lab));
                }
            }
        }
        cur = next;
    }
    cur
}

/// Connected graphs from the external nauty `geng` (degree range optional).
pub fn geng_source(
    geng: &str,
    n: usize,
    dmin: Option<usize>,
    dmax: Option<usize>,
) -> Result<impl Iterator<Item = String> + Send> {
    let mut cmd = Command::new(geng);
    cmd.arg("-c").arg("-q");
    if let Some(d) = dmin {
        cmd.arg("-d").arg(d.to_string());
    }
    if let Some(d) = dmax {
        cmd.arg("-D").arg(d.to_string());
    }
    cmd.arg(n.to_string())
        .stdout(Stdio::piped())
        .stderr(Stdio::null());
    let mut child = cmd.spawn().with_context(|| format!("cannot run {geng}"))?;
    let out = child.stdout.take().context("no stdout")?;
    Ok(BufReader::new(out).lines().map_while(|l| l.ok()))
}

/// Scan all connected `n`-vertex graphs with the native generator.
pub fn scan_n(p: &Probe, n: usize, opts: &ScanOpts) -> Result<ScanResult> {
    let resources = caylex_core::ResourceContext::capture();
    crate::resource_work(&resources, || {
        ensure!(
            n >= p.k,
            "host order {n} is smaller than the probe order {}",
            p.k
        );
        scan_stream(
            p,
            connected_graphs(n).into_iter().map(|g| g.to_graph6()),
            opts,
        )
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn native_generator_counts() {
        // connected graphs: 1, 1, 2, 6, 21, 112, 853
        let want = [1usize, 1, 2, 6, 21, 112];
        for (i, w) in want.iter().enumerate() {
            assert_eq!(connected_graphs(i + 1).len(), *w, "n={}", i + 1);
        }
    }

    #[test]
    fn filter_is_sound_exhaustively() {
        // the filter must never reject a graph that the exact test accepts
        let probes = [
            Graph::path(3),
            Graph::complete(2),
            Graph::cycle(4),
            Graph::star(3),
            Graph::path(4),
            Graph::empty(2),
        ];
        for y in probes {
            let p = Probe::new(&y).unwrap();
            for n in p.k..=6 {
                let with = scan_n(
                    &p,
                    n,
                    &ScanOpts {
                        filter: true,
                        jobs: 2,
                        ..Default::default()
                    },
                )
                .unwrap();
                let without = scan_n(
                    &p,
                    n,
                    &ScanOpts {
                        filter: false,
                        jobs: 2,
                        ..Default::default()
                    },
                )
                .unwrap();
                let a: Vec<_> = with
                    .sorted()
                    .iter()
                    .map(|(k, e)| ((*k).clone(), e.count))
                    .collect();
                let b: Vec<_> = without
                    .sorted()
                    .iter()
                    .map(|(k, e)| ((*k).clone(), e.count))
                    .collect();
                assert_eq!(a, b, "probe {} n={n}", y.to_graph6());
                assert!(with.stats.exact_tests <= without.stats.exact_tests);
            }
        }
    }

    /// The target-compatibility stage keeps every realization of the target:
    /// a scan restricted to one type finds exactly that type's realizations.
    #[test]
    fn target_filter_is_sound() {
        for y in [
            Graph::path(3),
            Graph::star(3),
            Graph::path(4),
            Graph::cycle(4),
        ] {
            let p = Probe::new(&y).unwrap();
            for n in p.k..=7 {
                let all = scan_n(
                    &p,
                    n,
                    &ScanOpts {
                        jobs: 2,
                        ..Default::default()
                    },
                )
                .unwrap();
                for (key, e) in all.sorted() {
                    let one = scan_n(
                        &p,
                        n,
                        &ScanOpts {
                            jobs: 2,
                            targets: Some(vec![e.ty.clone()]),
                            ..Default::default()
                        },
                    )
                    .unwrap();
                    let got: Vec<_> = one
                        .sorted()
                        .iter()
                        .map(|(k, e)| ((*k).clone(), e.count))
                        .collect();
                    assert_eq!(
                        got,
                        vec![(key.clone(), e.count)],
                        "probe {} n={n}",
                        y.to_graph6()
                    );
                }
            }
        }
    }

    #[test]
    fn edge_probe_realizations_are_edge_transitive_graphs() {
        // probe K2, n=5: edge-transitive connected graphs on 5 vertices:
        // C5, K5, K_{1,4}, K_{2,3}? (K23 is not edge-transitive? it is: Aut=S2xS3 acts transitively on edges) -> C5, K5, K14, K23
        let p = Probe::new(&Graph::complete(2)).unwrap();
        let r = scan_n(
            &p,
            5,
            &ScanOpts {
                jobs: 1,
                ..Default::default()
            },
        )
        .unwrap();
        let total: u64 = r.entries.values().map(|e| e.count).sum();
        // K1,4 and K2,3 have two vertex orbits (type pi = {0},{1}); C5 and K5 one orbit with H of order 2
        assert_eq!(total, 4);
    }

    /// Reference values produced by the original drlib (GAP 4.16.1 + C core,
    /// `DR_ScanGraphs`, 2026-11-07): (probe graph6, n, #realizing graphs, #types).
    const DRLIB_REFERENCE: &[(&str, usize, u64, usize)] = &[
        ("Bo", 3, 1, 1),
        ("Bo", 4, 5, 4),
        ("Bo", 5, 7, 3),
        ("Bo", 6, 16, 5),
        ("Bo", 7, 15, 3),
        ("A_", 2, 1, 1),
        ("A_", 3, 2, 2),
        ("A_", 4, 3, 2),
        ("A_", 5, 4, 2),
        ("A_", 6, 6, 2),
        ("A_", 7, 5, 2),
        ("Cl", 4, 1, 1),
        ("Cl", 5, 2, 2),
        ("Cl", 6, 10, 6),
        ("Cl", 7, 22, 4),
        ("Cr", 4, 1, 1),
        ("Cr", 5, 2, 2),
        ("Cr", 6, 10, 6),
        ("Cr", 7, 22, 4),
    ];

    #[test]
    fn matches_original_drlib_scan() {
        for &(g6, n, real, types) in DRLIB_REFERENCE {
            let p = Probe::new(&Graph::from_graph6(g6).unwrap()).unwrap();
            let r = scan_n(&p, n, &ScanOpts::default()).unwrap();
            assert_eq!(
                (r.stats.realizations, r.entries.len()),
                (real, types),
                "probe {g6} n={n}"
            );
        }
    }
}
