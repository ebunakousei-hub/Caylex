//! Result files and "known type" bookkeeping
//! (port of `drlib/lib/io.g` and the `Scan{File,Missing}` parts of `scan.g`).
//!
//! The JSON-lines format is the one drlib writes, so the existing
//! `drlib/results/*.jsonl` files can be read directly:
//! `{"k","order","pi":[[1-based blocks]],"H":[[1-based images of generators]],"Y":graph6,"saturated","witness":{...}}`.

use std::io::{BufRead, Write};
use std::path::Path;

use anyhow::{Context, Result, ensure};
use serde_json::{Value, json};

use super::aut::canonical_form;
use super::copies::Probe;
use super::graph::Graph;
use super::perm::{Perm, PermGroup};
use super::scan::{ScanOpts, ScanResult, scan_geng, scan_n, scan_stream};
use super::types::{Mode, Type, all_h_types, all_types, h_type_key, type_key};

/// JSON record of a type (drlib's `DR_TypeData`, 1-based).
pub fn type_json(y: &Graph, t: &Type, witness: Option<Value>) -> Value {
    let gens: Vec<Vec<u32>> =
        t.h.generators()
            .iter()
            .map(|g| g.iter().map(|x| x + 1).collect())
            .collect();
    let pi: Vec<Vec<usize>> = t
        .blocks()
        .iter()
        .map(|b| b.iter().map(|y| y + 1).collect())
        .collect();
    let mut v = json!({
        "Y": y.to_graph6(), "k": y.n(), "H": if gens.is_empty() { vec![(1..=y.n() as u32).collect::<Vec<_>>()] } else { gens },
        "order": t.h.order().to_string().parse::<u64>().unwrap_or(u64::MAX), "pi": pi, "saturated": t.is_saturated(),
    });
    if let Some(w) = witness {
        v["witness"] = w;
    }
    v
}

pub fn append_result(file: &Path, y: &Graph, t: &Type, witness: Value) -> Result<()> {
    let mut f = std::fs::OpenOptions::new()
        .create(true)
        .append(true)
        .open(file)?;
    writeln!(
        f,
        "{}",
        serde_json::to_string(&type_json(y, t, Some(witness)))?
    )?;
    Ok(())
}

pub struct ResultRow {
    pub y: Graph,
    pub ty: Type,
    pub witness: Value,
}

/// Parse one record into `(Y, type, witness)`.
pub fn parse_row(v: &Value) -> Result<ResultRow> {
    let y = Graph::from_graph6(v["Y"].as_str().context("missing Y")?)?;
    let k = y.n();
    let gens: Vec<Perm> = v["H"]
        .as_array()
        .context("missing H")?
        .iter()
        .map(|g| {
            g.as_array()
                .unwrap()
                .iter()
                .map(|x| x.as_u64().unwrap() as u32 - 1)
                .collect()
        })
        .collect();
    for g in &gens {
        super::graph::check_perm(g, k)?;
    }
    let mut pi = vec![0u8; k];
    for (b, block) in v["pi"].as_array().context("missing pi")?.iter().enumerate() {
        for y in block.as_array().unwrap() {
            let y = y.as_u64().unwrap() as usize - 1;
            ensure!(y < k, "pi point out of range");
            pi[y] = b as u8;
        }
    }
    Ok(ResultRow {
        y,
        ty: Type::new(PermGroup::new(k, gens), &pi),
        witness: v["witness"].clone(),
    })
}

pub fn read_results(file: &Path) -> Result<Vec<ResultRow>> {
    let rd = std::io::BufReader::new(
        std::fs::File::open(file).with_context(|| format!("cannot open {}", file.display()))?,
    );
    let mut rows = Vec::new();
    for line in rd.lines() {
        let line = line?;
        if line.trim().is_empty() {
            continue;
        }
        rows.push(parse_row(&serde_json::from_str(&line)?)?);
    }
    Ok(rows)
}

/// Rename the positions of a type: old position `i` becomes `p[i]`.
pub fn map_type(t: &Type, p: &[u32]) -> Type {
    let k = p.len();
    let gens: Vec<Perm> =
        t.h.generators()
            .iter()
            .map(|h| {
                let mut q = vec![0u32; k];
                for i in 0..k {
                    q[p[i] as usize] = p[h[i] as usize];
                }
                q
            })
            .collect();
    let mut pi = vec![0u8; k];
    for i in 0..k {
        pi[p[i] as usize] = t.pi[i];
    }
    Type::new(PermGroup::new(k, gens), &pi)
}

/// An isomorphism `z -> y` (as `p[z_vertex] = y_vertex`), if the graphs are isomorphic.
pub fn isomorphism(z: &Graph, y: &Graph) -> Option<Perm> {
    if z.n() != y.n() {
        return None;
    }
    let (cz, lz) = canonical_form(z, None);
    let (cy, ly) = canonical_form(y, None);
    if cz != cy {
        return None;
    }
    // z --lz--> canon <--ly-- y
    let mut ly_inv = vec![0u32; y.n()];
    for (v, &l) in ly.iter().enumerate() {
        ly_inv[l as usize] = v as u32;
    }
    Some(lz.iter().map(|&l| ly_inv[l as usize]).collect())
}

/// Types of the probe `y` that are already known from result rows.  A row for
/// `Z` counts when `Z` or its complement is isomorphic to `y` (a realization of
/// `Z` is a realization of its complement of the same type).
pub fn known_types(y: &Graph, rows: &[ResultRow]) -> Vec<Type> {
    let comp = y.complement();
    let mut out = Vec::new();
    for r in rows {
        if r.y.n() != y.n() {
            continue;
        }
        let p = isomorphism(&r.y, y)
            .or_else(|| isomorphism(&r.y.complement(), y))
            .or_else(|| isomorphism(&r.y, &comp).map(|_| ()).and(None));
        if let Some(p) = p {
            out.push(map_type(&r.ty, &p));
        }
    }
    out
}

/// Scan a file of graph6 hosts (one per line).
pub fn scan_file(p: &Probe, file: &Path, opts: &ScanOpts) -> Result<ScanResult> {
    let rd = std::io::BufReader::new(
        std::fs::File::open(file).with_context(|| format!("cannot open {}", file.display()))?,
    );
    scan_stream(
        p,
        rd.lines()
            .map_while(|l| l.ok())
            .filter(|l| !l.trim().is_empty()),
        opts,
    )
}

/// All types of the probe (in the mode's sense) that are not in `have`.
pub fn types_missing(p: &Probe, have: &[Type], mode: Mode) -> Result<Vec<Type>> {
    let all = if mode.match_pi() {
        all_types(p)?
    } else {
        all_h_types(p)?
    };
    let key = |t: &Type| {
        if mode.match_pi() {
            type_key(p, t)
        } else {
            h_type_key(p, &t.h)
        }
    };
    let have_keys: std::collections::HashSet<String> =
        have.iter().map(key).collect::<Result<_>>()?;
    let mut out = Vec::new();
    for t in all {
        if !have_keys.contains(&key(&t)?) {
            out.push(t);
        }
    }
    Ok(out)
}

pub struct MissingResult {
    pub scan: ScanResult,
    /// Types for which no realization was found up to `nmax`.
    pub missing: Vec<Type>,
    pub per_n: Vec<(usize, usize)>,
}

/// Scan `n = nmin..=nmax` for only those types not yet known (`DR_ScanMissing`).
/// Types found at one order are removed from the targets of the next, which
/// strengthens the filters (`M` = largest target block count).
pub fn scan_missing(
    p: &Probe,
    nmin: usize,
    nmax: usize,
    known: &[Type],
    opts: &ScanOpts,
    geng: Option<&str>,
) -> Result<MissingResult> {
    let mut targets = types_missing(p, known, opts.mode)?;
    let mut total = ScanResult::default();
    let mut per_n = Vec::new();
    for n in nmin.max(p.k)..=nmax {
        if targets.is_empty() {
            break;
        }
        let o = ScanOpts {
            targets: Some(targets.clone()),
            ..opts.clone()
        };
        let r = match geng {
            Some(g) => scan_geng(p, g, n, &o)?,
            None => scan_n(p, n, &o)?,
        };
        let found: Vec<Type> = r.entries.values().map(|e| e.ty.clone()).collect();
        targets = types_missing(p, &found, opts.mode)?
            .into_iter()
            .filter(|t| {
                let key = |t: &Type| {
                    if opts.mode.match_pi() {
                        type_key(p, t)
                    } else {
                        h_type_key(p, &t.h)
                    }
                };
                targets.iter().any(|u| key(u).ok() == key(t).ok())
            })
            .collect();
        per_n.push((n, targets.len()));
        // merge into the running table (keys are mode-dependent canonical keys)
        for (k, e) in r.entries {
            total.entries.entry(k).or_insert(e);
        }
        total.stats.read += r.stats.read;
        total.stats.exact_tests += r.stats.exact_tests;
        total.stats.realizations += r.stats.realizations;
    }
    Ok(MissingResult {
        scan: total,
        missing: targets,
        per_n,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn row_roundtrip_and_type_transport() {
        let y = Graph::path(3);
        let p = Probe::new(&y).unwrap();
        let t = &super::super::types::all_types(&p).unwrap()[3];
        let v = type_json(&y, t, None);
        let row = parse_row(&v).unwrap();
        assert_eq!(type_key(&p, &row.ty).unwrap(), type_key(&p, t).unwrap());
        // relabel Y by a permutation and transport the type back
        let q: Perm = vec![2, 0, 1];
        let y2 = y.relabel(&q);
        let iso = isomorphism(&y2, &y).unwrap();
        let t2 = map_type(&map_type(t, &q), &iso);
        assert_eq!(type_key(&p, &t2).unwrap(), type_key(&p, t).unwrap());
        // complement transports types too
        let k = known_types(
            &y.complement(),
            &[ResultRow {
                y: y.clone(),
                ty: t.clone(),
                witness: Value::Null,
            }],
        );
        assert_eq!(k.len(), 1);
    }

    #[test]
    fn scan_missing_finds_all_but_the_half_arc_transitive_type() {
        // Probe K2 has three types.  The type (H = 1, pi = {1,2}) needs an
        // edge-transitive, vertex-transitive graph whose edge stabilizer does not
        // swap the endpoints (half-arc-transitive; smallest has 27 vertices),
        // so it is the only type still missing for n <= 7.
        let p = Probe::new(&Graph::complete(2)).unwrap();
        assert_eq!(super::super::types::all_types(&p).unwrap().len(), 3);
        let r = scan_missing(
            &p,
            2,
            7,
            &[],
            &ScanOpts {
                jobs: 2,
                ..Default::default()
            },
            None,
        )
        .unwrap();
        assert_eq!(r.scan.entries.len(), 2);
        assert_eq!(r.missing.len(), 1);
        assert_eq!(r.missing[0].h.order(), 1);
        assert_eq!(r.missing[0].blocks().len(), 1);
        // with that type declared known, nothing is left to scan for
        let known = known_types(
            &Graph::complete(2),
            &[ResultRow {
                y: Graph::complete(2),
                ty: r.missing[0].clone(),
                witness: Value::Null,
            }],
        );
        let r2 = scan_missing(
            &p,
            2,
            5,
            &known,
            &ScanOpts {
                jobs: 2,
                ..Default::default()
            },
            None,
        )
        .unwrap();
        assert!(r2.missing.is_empty());
    }
}
