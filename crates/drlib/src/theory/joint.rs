//! Simultaneous realization of a family of probes.
//!
//! For a family `F = <K_1, Y_1, ..., Y_k>` and a host `B`, the restriction of
//! the orbit presheaf `O_{B, Aut B}` to `F` records, for each probe, the type
//! `(H_i, pi_i)` (with (T) and (C1)) and the **joint fusion**
//! `phi_i : V(Y_i) -> O = V(B)/Aut(B)` given by a copy `f_i`:
//! `phi_i(y)` is the vertex orbit of `f_i(y)`.  `pi_i` is the fibre partition
//! of `phi_i`; what `phi` adds is how the blocks of different probes are
//! identified in the common set `O` (Proposition D of note 12).
//!
//! [`joint_key`] is the canonical form of the data `(H_i, phi_i)_i` up to a
//! common relabelling of `O` and the choice of the copy `f_i` (an element of
//! `Aut(Y_i)` per probe, acting on `H_i` by conjugation and on `phi_i` by
//! composition).  Two hosts with the same key restrict to isomorphic
//! presheaves on `F` when no probe embeds in another (Proposition D); when
//! there are embeddings between the probes the key is still an invariant, but
//! the presheaf carries further restriction data.
//!
//! [`scan_family`] collects the joint keys realized by all connected graphs of
//! one order, computing `Aut(B)` once per surviving host and applying each
//! probe's necessary-condition filter ([`crate::scan`]) first.

use std::collections::{BTreeMap, HashMap};
use std::io::{BufRead, BufReader};
use std::process::{Command, Stdio};
use std::sync::Mutex;

use anyhow::{Context, Result, bail, ensure};

use super::analyse::{AnalyseOpts, Analysis, analyse};
use super::aut::automorphism_group;
use super::copies::Probe;
use super::graph::Graph;
use super::perm::{PermGroup, inverse};
use super::scan::{Verdict, degree_kinds_g6, filter};
use super::types::{Mode, h_key};

/// A family of probes `Y_1, ..., Y_k` (the point `K_1` is implicit).
pub struct Family {
    pub probes: Vec<Probe>,
}

impl Family {
    pub fn new(graphs: &[Graph]) -> Result<Family> {
        ensure!(!graphs.is_empty(), "empty family");
        let probes = graphs.iter().map(Probe::new).collect::<Result<Vec<_>>>()?;
        for p in &probes {
            ensure!(
                p.aut_elems.is_some(),
                "|Aut(Y)| of a probe exceeds the explicit-enumeration cap"
            );
        }
        Ok(Family { probes })
    }

    /// Does some probe embed (as an induced subgraph) in another one?
    pub fn has_embeddings_between(&self) -> bool {
        self.probes.iter().enumerate().any(|(i, a)| {
            self.probes.iter().enumerate().any(|(j, b)| {
                i != j
                    && a.k <= b.k
                    && !super::copies::all_copies(a, &a.work_graph(&b.y)).is_empty()
            })
        })
    }
}

/// The analysis of one host against a whole family.
#[derive(Clone, Debug)]
pub struct JointAnalysis {
    pub n: usize,
    pub aut_size: u128,
    /// Number of vertex orbits of `Aut(B)`.
    pub n_orbits: usize,
    /// Per probe: the single-probe analysis (with the shared `Aut(B)`).
    pub per: Vec<Analysis>,
    /// Per probe: `phi_i(y)` = orbit id of `f_i(y)` (`None` if there is no copy).
    pub phi: Vec<Option<Vec<usize>>>,
}

impl JointAnalysis {
    /// Every probe is realized (T, and (C1) if the mode asks for it).
    pub fn realization(&self, mode: Mode) -> bool {
        self.per.iter().all(|a| a.realization(mode))
    }

    /// Cycle rank of the incidence graph whose nodes are the probes and the
    /// vertex orbits met by them, with one edge `(i, o)` for each block of
    /// `pi_i` (orbit `o` in the image of `phi_i`): `|E| - |V| + #components`.
    pub fn incidence_cycle_rank(&self) -> usize {
        let k = self.phi.len();
        let mut node: HashMap<usize, usize> = HashMap::new();
        let mut edges = Vec::new();
        for (i, ph) in self.phi.iter().enumerate() {
            let Some(ph) = ph else { continue };
            let mut seen: Vec<usize> = ph.clone();
            seen.sort_unstable();
            seen.dedup();
            for o in seen {
                let next = k + node.len();
                let v = *node.entry(o).or_insert(next);
                edges.push((i, v));
            }
        }
        let nv = k + node.len();
        let mut uf: Vec<usize> = (0..nv).collect();
        fn find(uf: &mut [usize], mut x: usize) -> usize {
            while uf[x] != x {
                uf[x] = uf[uf[x]];
                x = uf[x];
            }
            x
        }
        let mut comps = nv;
        for &(a, b) in &edges {
            let (ra, rb) = (find(&mut uf, a), find(&mut uf, b));
            if ra != rb {
                uf[ra] = rb;
                comps -= 1;
            }
        }
        edges.len() + comps - nv
    }
}

/// Analyse `b` against every probe of the family with one automorphism group.
pub fn analyse_family(fam: &Family, b: &Graph, aut: Option<PermGroup>) -> JointAnalysis {
    // Aut(B) = Aut(complement B): one group serves probes searched in either graph
    let aut = aut.unwrap_or_else(|| automorphism_group(b, None));
    let oid = aut.orbit_ids();
    let per: Vec<Analysis> = fam
        .probes
        .iter()
        .map(|p| {
            analyse(
                p,
                b,
                &AnalyseOpts {
                    aut: Some(aut.clone()),
                },
            )
        })
        .collect();
    let phi = per
        .iter()
        .map(|a| a.f0.as_ref().map(|f| f.iter().map(|&v| oid[v]).collect()))
        .collect();
    let n_orbits = oid.iter().copied().max().map_or(0, |m| m + 1);
    JointAnalysis {
        n: b.n(),
        aut_size: aut.order(),
        n_orbits,
        per,
        phi,
    }
}

/// Canonical key of the joint data `(H_i, phi_i)_i` (see the module
/// documentation).  Each probe contributes a length-prefixed segment
/// `[k_i, labels..., |h|, h-key bytes...]`, so the lexicographic minimum over
/// `prod Aut(Y_i)` is found probe by probe, branching only on ties.
pub fn joint_key(fam: &Family, ja: &JointAnalysis) -> Result<String> {
    let mut data = Vec::new();
    for (p, (a, ph)) in fam.probes.iter().zip(ja.per.iter().zip(&ja.phi)) {
        let (Some(t), Some(ph)) = (&a.ty, ph) else {
            bail!("a probe has no copy")
        };
        // without (T) the copy, hence (H_i, phi_i), depends on a choice of copy orbit
        ensure!(a.t, "the joint key needs (T) for every probe");
        data.push((p, t.h.elements(usize::MAX).unwrap(), ph.clone()));
    }
    let mut best: Option<Vec<u32>> = None;
    let mut states: Vec<(Vec<u32>, HashMap<usize, u32>)> = vec![(Vec::new(), HashMap::new())];
    for (p, hel, ph) in &data {
        let mut next: Vec<(Vec<u32>, HashMap<usize, u32>)> = Vec::new();
        let mut seg_best: Option<Vec<u32>> = None;
        for (prefix, labels) in &states {
            for a in p.aut_elems.as_ref().unwrap() {
                let ai = inverse(a);
                let mut lab = labels.clone();
                let mut seg = vec![p.k as u32];
                for y in 0..p.k {
                    let o = ph[a[y] as usize];
                    let l = lab.len() as u32;
                    seg.push(*lab.entry(o).or_insert(l));
                }
                let hk = h_key(hel, a, &ai, p.k);
                seg.push(hk.len() as u32);
                seg.extend(hk.bytes().map(u32::from));
                match seg_best.as_ref().map(|b| seg.cmp(b)) {
                    Some(std::cmp::Ordering::Greater) => continue,
                    Some(std::cmp::Ordering::Less) | None => {
                        seg_best = Some(seg.clone());
                        next.clear();
                    }
                    Some(std::cmp::Ordering::Equal) => {}
                }
                let mut full = prefix.clone();
                full.extend(&seg);
                // different branches may reach the same relabelling: keep one
                if !next.iter().any(|(f, l)| *f == full && *l == lab) {
                    next.push((full, lab));
                }
            }
        }
        // prefixes are equal across `states` (they were minimal), so the
        // segment minimum is global
        states = next;
        best = states.first().map(|s| s.0.clone());
    }
    let best = best.unwrap();
    Ok(best
        .iter()
        .map(|x| x.to_string())
        .collect::<Vec<_>>()
        .join("."))
}

/// One realized joint key of a scan.
#[derive(Clone, Debug)]
pub struct JointEntry {
    pub count: u64,
    pub witnesses: Vec<String>,
    /// Per probe: the type description.
    pub types: Vec<String>,
    pub n_orbits: usize,
    pub incidence_cycle_rank: usize,
}

#[derive(Clone, Debug, Default)]
pub struct JointScan {
    pub entries: BTreeMap<String, JointEntry>,
    pub read: u64,
    pub filtered: u64,
    pub exact_tests: u64,
    pub realizations: u64,
}

impl JointScan {
    fn merge(&mut self, o: JointScan, max_witness: usize) {
        self.read += o.read;
        self.filtered += o.filtered;
        self.exact_tests += o.exact_tests;
        self.realizations += o.realizations;
        for (k, e) in o.entries {
            match self.entries.get_mut(&k) {
                Some(x) => {
                    x.count += e.count;
                    for w in e.witnesses {
                        if x.witnesses.len() < max_witness {
                            x.witnesses.push(w);
                        }
                    }
                }
                None => {
                    self.entries.insert(k, e);
                }
            }
        }
    }
}

#[derive(Clone)]
pub struct JointScanOpts {
    pub mode: Mode,
    pub jobs: usize,
    pub max_witness: usize,
    pub filter: bool,
}

impl Default for JointScanOpts {
    fn default() -> Self {
        JointScanOpts {
            mode: Mode::Dr1Plus,
            jobs: std::thread::available_parallelism().map_or(1, |n| n.get()),
            max_witness: 3,
            filter: true,
        }
    }
}

fn process(fam: &Family, line: &str, opts: &JointScanOpts, out: &mut JointScan) -> Result<()> {
    caylex_core::resources::checkpoint()?;
    out.read += 1;
    let line = line.trim_end();
    if line.is_empty() {
        return Ok(());
    }
    if opts.filter {
        // every probe must pass its own necessary conditions (cheapest bound first)
        let mmin = fam.probes.iter().map(|p| p.k).min().unwrap();
        if opts.mode.c1() && degree_kinds_g6(line.as_bytes()).is_some_and(|d| d > mmin) {
            out.filtered += 1;
            return Ok(());
        }
    }
    let b = Graph::from_graph6(line)?;
    if opts.filter {
        for p in &fam.probes {
            let bw = p.work_graph(&b);
            let m = if opts.mode.c1() { p.k } else { b.n() };
            if !matches!(filter(p, &bw, m, opts.mode.c1(), None), Verdict::Pass) {
                out.filtered += 1;
                return Ok(());
            }
        }
    }
    out.exact_tests += 1;
    let ja = analyse_family(fam, &b, None);
    if !ja.realization(opts.mode) {
        return Ok(());
    }
    out.realizations += 1;
    let key = joint_key(fam, &ja)?;
    let e = out.entries.entry(key).or_insert_with(|| JointEntry {
        count: 0,
        witnesses: Vec::new(),
        types: ja
            .per
            .iter()
            .map(|a| a.ty.as_ref().unwrap().describe())
            .collect(),
        n_orbits: ja.n_orbits,
        incidence_cycle_rank: ja.incidence_cycle_rank(),
    });
    e.count += 1;
    if e.witnesses.len() < opts.max_witness {
        e.witnesses.push(line.to_string());
    }
    Ok(())
}

/// Joint keys realized by a stream of graph6 hosts (parallel).
pub fn scan_family_stream<I>(fam: &Family, graphs: I, opts: &JointScanOpts) -> Result<JointScan>
where
    I: Iterator<Item = String> + Send,
{
    let resources = caylex_core::ResourceContext::capture();
    crate::resource_work(&resources, || {
        let source = Mutex::new(graphs);
        let total = Mutex::new(JointScan::default());
        let err: Mutex<Option<anyhow::Error>> = Mutex::new(None);
        let inherited = &resources;
        std::thread::scope(|s| {
            for _ in 0..opts.jobs.max(1) {
                s.spawn(|| {
                    let run = || -> Result<()> {
                        let mut local = JointScan::default();
                        loop {
                            caylex_core::resources::checkpoint()?;
                            let batch: Vec<String> =
                                source.lock().unwrap().by_ref().take(128).collect();
                            if batch.is_empty() {
                                break;
                            }
                            for l in &batch {
                                process(fam, l, opts, &mut local)?;
                            }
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

/// Joint keys realized by the connected graphs on `n` vertices: the native
/// generator, or one external `geng` process per worker (`res/mod`).
pub fn scan_family(
    fam: &Family,
    n: usize,
    geng: Option<&str>,
    opts: &JointScanOpts,
) -> Result<JointScan> {
    let resources = caylex_core::ResourceContext::capture();
    crate::resource_work(&resources, || {
        let kmax = fam.probes.iter().map(|p| p.k).max().unwrap();
        ensure!(n >= kmax, "host order {n} is smaller than a probe");
        let Some(geng) = geng else {
            let graphs = super::scan::connected_graphs(n);
            return scan_family_stream(fam, graphs.into_iter().map(|g| g.to_graph6()), opts);
        };
        let jobs = opts.jobs.max(1);
        // every probe's `DR_DegreeRange` holds: intersect them (degrees of the
        // working graphs, converted to the host for complemented probes)
        let (mut lo, mut hi) = (0usize, n - 1);
        for p in &fam.probes {
            let (a, b) = super::scan::degree_range(p, n, None, opts.mode);
            let (a, b) = if p.comp {
                (n - 1 - b.min(n - 1), n - 1 - a.min(n - 1))
            } else {
                (a, b)
            };
            lo = lo.max(a);
            hi = hi.min(b);
        }
        if lo > hi {
            return Ok(JointScan::default());
        }
        let dargs = [format!("-d{lo}"), format!("-D{hi}")];
        let dargs = &dargs;
        let total = Mutex::new(JointScan::default());
        let err: Mutex<Option<anyhow::Error>> = Mutex::new(None);
        let inherited = &resources;
        std::thread::scope(|s| {
            for r in 0..jobs {
                let (total, err) = (&total, &err);
                s.spawn(move || {
                    let run = || -> Result<JointScan> {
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
                        let rd = BufReader::with_capacity(
                            1 << 20,
                            child.stdout.take().context("no stdout")?,
                        );
                        let mut local = JointScan::default();
                        for line in rd.lines() {
                            process(fam, &line?, opts, &mut local)?;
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::types::type_key;

    fn g(s: &str) -> Graph {
        Graph::from_graph6(s).unwrap()
    }

    /// Note 12, Proposition D: the diamond and the butterfly give the same
    /// single types for P3 and K3 but different joint fusions.
    #[test]
    fn diamond_and_butterfly_differ_only_in_the_joint_fusion() {
        let fam = Family::new(&[Graph::path(3), Graph::complete(3)]).unwrap();
        let mut diamond = Graph::empty(4);
        for (a, b) in [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3)] {
            diamond.add_edge(a, b);
        }
        let mut butterfly = Graph::empty(5);
        for (a, b) in [(0, 1), (0, 2), (1, 2), (0, 3), (0, 4), (3, 4)] {
            butterfly.add_edge(a, b);
        }
        let jd = analyse_family(&fam, &diamond, None);
        let jb = analyse_family(&fam, &butterfly, None);
        assert!(jd.realization(Mode::Dr1Plus) && jb.realization(Mode::Dr1Plus));
        for i in 0..2 {
            let p = &fam.probes[i];
            assert_eq!(
                type_key(p, jd.per[i].ty.as_ref().unwrap()).unwrap(),
                type_key(p, jb.per[i].ty.as_ref().unwrap()).unwrap()
            );
        }
        assert_ne!(joint_key(&fam, &jd).unwrap(), joint_key(&fam, &jb).unwrap());
    }

    /// The joint key does not depend on the vertex labelling of the host
    /// (checked on every witness of the family scans up to 7 vertices).
    #[test]
    fn joint_key_is_invariant() {
        let mut seed = 7u64;
        let mut tested = 0;
        for fam in [
            vec![Graph::complete(3), Graph::cycle(4)],
            vec![Graph::path(3), Graph::complete(3)],
            vec![Graph::complete(2), Graph::empty(2)],
        ] {
            let fam = Family::new(&fam).unwrap();
            for n in 4..=7 {
                let sc = scan_family(
                    &fam,
                    n,
                    None,
                    &JointScanOpts {
                        jobs: 2,
                        max_witness: 2,
                        ..Default::default()
                    },
                )
                .unwrap();
                for (k0, e) in &sc.entries {
                    for w in &e.witnesses {
                        let host = g(w);
                        for _ in 0..5 {
                            let mut p: Vec<u32> = (0..n as u32).collect();
                            for i in (1..n).rev() {
                                seed = seed
                                    .wrapping_mul(6364136223846793005)
                                    .wrapping_add(1442695040888963407);
                                p.swap(i, (seed >> 33) as usize % (i + 1));
                            }
                            let jr = analyse_family(&fam, &host.relabel(&p), None);
                            assert_eq!(&joint_key(&fam, &jr).unwrap(), k0);
                        }
                        tested += 1;
                    }
                }
            }
        }
        assert!(tested >= 15, "only {tested} witnesses");
    }

    /// Note 12, corollary J3: for the family {K3, C4}, 4 of the 9 gluings are
    /// realized by graphs with at most 7 vertices.
    #[test]
    fn k3_c4_gluings_up_to_seven_vertices() {
        let fam = Family::new(&[Graph::complete(3), Graph::cycle(4)]).unwrap();
        let mut keys = std::collections::BTreeSet::new();
        for n in 4..=7 {
            keys.extend(
                scan_family(
                    &fam,
                    n,
                    None,
                    &JointScanOpts {
                        jobs: 2,
                        ..Default::default()
                    },
                )
                .unwrap()
                .entries
                .into_keys(),
            );
        }
        assert_eq!(keys.len(), 4);
    }

    /// The `geng` path (with the intersected degree range) agrees with the
    /// native generator.
    #[test]
    fn geng_family_scan_matches_native() {
        let Ok(st) = std::process::Command::new("geng")
            .arg("-q")
            .arg("1")
            .output()
        else {
            return;
        };
        if !st.status.success() {
            return;
        }
        for fam in [
            vec![Graph::complete(3), Graph::cycle(4)],
            vec![Graph::path(3), Graph::empty(2)],
        ] {
            let fam = Family::new(&fam).unwrap();
            for n in 5..=7 {
                let o = JointScanOpts {
                    jobs: 2,
                    ..Default::default()
                };
                let a: Vec<_> = scan_family(&fam, n, None, &o)
                    .unwrap()
                    .entries
                    .into_iter()
                    .map(|(k, e)| (k, e.count))
                    .collect();
                let b: Vec<_> = scan_family(&fam, n, Some("geng"), &o)
                    .unwrap()
                    .entries
                    .into_iter()
                    .map(|(k, e)| (k, e.count))
                    .collect();
                assert_eq!(a, b, "n={n}");
            }
        }
    }

    /// The family scan with the filter finds the same keys as without it.
    #[test]
    fn family_scan_filter_is_sound() {
        let fam = Family::new(&[Graph::complete(3), Graph::cycle(4)]).unwrap();
        for n in 4..=7 {
            let a = scan_family(
                &fam,
                n,
                None,
                &JointScanOpts {
                    jobs: 2,
                    ..Default::default()
                },
            )
            .unwrap();
            let b = scan_family(
                &fam,
                n,
                None,
                &JointScanOpts {
                    jobs: 2,
                    filter: false,
                    ..Default::default()
                },
            )
            .unwrap();
            let ka: Vec<(String, u64)> = a
                .entries
                .iter()
                .map(|(k, e)| (k.clone(), e.count))
                .collect();
            let kb: Vec<(String, u64)> = b
                .entries
                .iter()
                .map(|(k, e)| (k.clone(), e.count))
                .collect();
            assert_eq!(ka, kb, "n={n}");
        }
    }
}
