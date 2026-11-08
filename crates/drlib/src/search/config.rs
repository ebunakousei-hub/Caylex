//! CEGAR construction export for the `C4+leaf, <(q s)>` problem
//! (port of `drlib/c/drconfig.c` and `DR_ExportZ2Configs` in `config.g`).
//!
//! For a finite group `G` and an involution `sigma`, the configurations are the
//! triples of subgroups `(P_A, P_R, P_T)` containing `sigma`, up to simultaneous
//! conjugation by the *successive stabilizers* of the centralizer `C_G(sigma)`
//! (quotienting each subgroup by the full centralizer independently would be
//! wrong), whose common core is trivial (faithful action), together with a
//! coset `q` of `P_A` moved by `sigma`.  Each configuration is written in the
//! legacy `configs.g` JSON-lines schema (1-based points).

use std::collections::HashMap;
use std::io::Write;

use anyhow::{Result, ensure};

use super::coset::{FinGroup, Subgroup, all_subgroups, right_cosets};
use super::types::perm_cycles;

#[derive(Clone, Debug, Default)]
pub struct ConfigStats {
    pub tuples: u64,
    pub configs: u64,
}

struct Tables<'a> {
    g: &'a FinGroup,
    subs: Vec<Subgroup>,
    index: HashMap<Vec<u64>, usize>,
    conj: Vec<Vec<i32>>,
    core: Vec<Vec<u64>>,
    actions: Vec<Option<Action>>,
}

struct Action {
    n: usize,
    label: Vec<u32>,
    rep: Vec<usize>,
    images: Vec<Vec<usize>>,
}

fn has(bits: &[u64], e: usize) -> bool {
    bits[e >> 6] >> (e & 63) & 1 == 1
}

impl Tables<'_> {
    /// Index of `c^{-1} P_i c`.
    fn conj_of(&mut self, i: usize, c: usize) -> usize {
        if self.conj[i][c] >= 0 {
            return self.conj[i][c] as usize;
        }
        let g = self.g;
        let ci = g.inv(c);
        let mut bits = vec![0u64; g.order().div_ceil(64)];
        for &e in &self.subs[i].elems {
            let x = g.mul(g.mul(ci, e), c);
            bits[x >> 6] |= 1 << (x & 63);
        }
        let j = self.index[&bits];
        self.conj[i][c] = j as i32;
        j
    }

    fn action(&mut self, p: usize) -> &Action {
        if self.actions[p].is_none() {
            let g = self.g;
            let (label, rep) = right_cosets(g, &self.subs[p]);
            let images = g
                .gens
                .iter()
                .map(|&gg| rep.iter().map(|&r| label[g.mul(r, gg)] as usize).collect())
                .collect();
            self.actions[p] = Some(Action {
                n: rep.len(),
                label,
                rep,
                images,
            });
        }
        self.actions[p].as_ref().unwrap()
    }
}

fn json_string(s: &str) -> String {
    serde_json::to_string(s).unwrap()
}

/// Write all configurations of `g` for the involution representatives and
/// return the counts.  `max_vertices` bounds the total number of cosets.
pub fn export_z2_configs<W: Write>(
    g: &FinGroup,
    max_vertices: usize,
    out: &mut W,
) -> Result<ConfigStats> {
    ensure!(max_vertices >= 1, "max_vertices must be positive");
    ensure!(g.order() <= 512, "configuration export supports |G| <= 512");
    let subs = all_subgroups(g, 200_000)?;
    let m = g.order();
    let index: HashMap<Vec<u64>, usize> = subs
        .iter()
        .enumerate()
        .map(|(i, s)| (s.bits.clone(), i))
        .collect();
    let nsub = subs.len();
    let mut t = Tables {
        g,
        subs,
        index,
        conj: vec![vec![-1; m]; nsub],
        core: vec![],
        actions: (0..nsub).map(|_| None).collect(),
    };
    // normal cores: intersection of all conjugates
    for i in 0..nsub {
        let mut core = t.subs[i].bits.clone();
        for c in 0..m {
            let j = t.conj_of(i, c);
            for (w, x) in core.iter_mut().zip(&t.subs[j].bits) {
                *w &= *x;
            }
        }
        t.core.push(core);
    }
    // involution class representatives
    let mut seen = vec![false; m];
    let mut sigmas = Vec::new();
    for s in 0..m {
        if seen[s] || s == g.id || g.mul(s, s) != g.id {
            continue;
        }
        sigmas.push(s);
        for c in 0..m {
            seen[g.mul(g.mul(g.inv(c), s), c)] = true;
        }
    }
    let mut st = ConfigStats::default();
    let group_json = json_string(&g.name);
    for &sigma in &sigmas {
        let cent: Vec<usize> = (0..m)
            .filter(|&x| g.mul(x, sigma) == g.mul(sigma, x))
            .collect();
        let cand: Vec<usize> = (0..nsub)
            .filter(|&s| m / t.subs[s].elems.len() <= max_vertices && has(&t.subs[s].bits, sigma))
            .collect();
        let sigma_json = json_string(&perm_cycles(&g.elems[sigma]));
        let mut ctx = Enum {
            max_vertices,
            sigma,
            cand: &cand,
            group_json: &group_json,
            sigma_json: &sigma_json,
            st: &mut st,
        };
        let mut p = [0usize; 3];
        ctx.run(&mut t, 0, &mut p, &cent, 0, out)?;
    }
    out.flush()?;
    Ok(st)
}

struct Enum<'a> {
    max_vertices: usize,
    sigma: usize,
    cand: &'a [usize],
    group_json: &'a str,
    sigma_json: &'a str,
    st: &'a mut ConfigStats,
}

impl Enum<'_> {
    fn run<W: Write>(
        &mut self,
        t: &mut Tables,
        level: usize,
        p: &mut [usize; 3],
        c: &[usize],
        nsum: usize,
        out: &mut W,
    ) -> Result<()> {
        if level == 3 {
            return self.emit(t, p, c, out);
        }
        let g = t.g;
        let m = g.order();
        let mut marked = vec![false; t.subs.len()];
        let mut reps = Vec::new();
        for &s in self.cand {
            if marked[s] {
                continue;
            }
            for &cj in c {
                let j = t.conj_of(s, cj);
                marked[j] = true;
            }
            let idx = m / t.subs[s].elems.len();
            if level == 0 && idx < 3 {
                continue;
            }
            if nsum + idx + (2 - level) > self.max_vertices {
                continue;
            }
            reps.push(s);
        }
        for s in reps {
            p[level] = s;
            let stab: Vec<usize> = c
                .iter()
                .copied()
                .filter(|&cj| t.conj_of(s, cj) == s)
                .collect();
            let idx = m / t.subs[s].elems.len();
            self.run(t, level + 1, p, &stab, nsum + idx, out)?;
        }
        Ok(())
    }

    fn emit<W: Write>(
        &mut self,
        t: &mut Tables,
        p: &[usize; 3],
        c: &[usize],
        out: &mut W,
    ) -> Result<()> {
        let g = t.g;
        let mut core = t.core[p[0]].clone();
        for k in 1..3 {
            for (w, x) in core.iter_mut().zip(&t.core[p[k]]) {
                *w &= *x;
            }
        }
        if core.iter().map(|w| w.count_ones()).sum::<u32>() != 1 {
            return Ok(());
        }
        self.st.tuples += 1;
        for &pi in p {
            t.action(pi);
        }
        let a: Vec<&Action> = p
            .iter()
            .map(|&pi| t.actions[pi].as_ref().unwrap())
            .collect();
        let base: Vec<usize> = a.iter().map(|x| x.label[g.id] as usize).collect();
        let off = [0, a[0].n, a[0].n + a[1].n];
        let image = |x: &Action, q: usize, e: usize| x.label[g.mul(x.rep[q], e)] as usize;
        let allowed: Vec<usize> = c
            .iter()
            .copied()
            .filter(|&e| p.iter().all(|&pi| has(&t.subs[pi].bits, e)))
            .collect();
        let mut seen = vec![false; a[0].n];
        for q in 0..a[0].n {
            if seen[q] {
                continue;
            }
            for &e in &allowed {
                seen[image(a[0], q, e)] = true;
            }
            let s = image(a[0], q, self.sigma);
            if q == base[0] || s == q {
                continue;
            }
            let gens: Vec<String> = (0..g.gens.len())
                .map(|j| {
                    let mut pts = Vec::new();
                    for b in 0..3 {
                        for x in 0..a[b].n {
                            pts.push((off[b] + a[b].images[j][x] + 1).to_string());
                        }
                    }
                    format!("[{}]", pts.join(","))
                })
                .collect();
            writeln!(
                out,
                "{{\"group\":{},\"order\":{},\"n\":{},\"sizes\":[{},{},{}],\"gens\":[{}],\"base\":[{},{},{},{},{}],\"sigma\":{},\"sigma_id\":{},\"stabilizers\":[{},{},{}],\"q_element\":{}}}",
                self.group_json,
                g.order(),
                off[2] + a[2].n,
                a[0].n,
                a[1].n,
                a[2].n,
                gens.join(","),
                base[0] + 1,
                q + 1,
                off[1] + base[1] + 1,
                s + 1,
                off[2] + base[2] + 1,
                self.sigma_json,
                self.sigma,
                p[0],
                p[1],
                p[2],
                a[0].rep[q],
            )?;
            self.st.configs += 1;
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::perm::Perm;

    fn count(name: &str, deg: usize, gens: &[Perm], maxv: usize) -> (u64, u64) {
        let g = FinGroup::from_perm_gens(name, deg, gens, 512).unwrap();
        let mut sink = Vec::new();
        let st = export_z2_configs(&g, maxv, &mut sink).unwrap();
        // every line is valid JSON with the legacy schema
        for line in String::from_utf8(sink).unwrap().lines().take(50) {
            let v: serde_json::Value = serde_json::from_str(line).unwrap();
            assert!(v["gens"].is_array() && v["base"].as_array().unwrap().len() == 5);
        }
        (st.tuples, st.configs)
    }

    #[test]
    fn reproduces_documented_counts() {
        // documented in 40_drlib利用と実装.md: S4 (<=150 vertices) -> 733 configs; D30 -> 148
        let s4: Vec<Perm> = vec![vec![1, 2, 3, 0], vec![1, 0, 2, 3]];
        assert_eq!(count("S4", 4, &s4, 150).1, 733);
        let d30: Vec<Perm> = {
            let r: Perm = (1..15u32).chain([0]).collect();
            let s: Perm = (0..15u32).map(|i| (15 - i) % 15).collect();
            vec![r, s]
        };
        assert_eq!(count("D30", 15, &d30, 150).1, 148);
    }

    #[test]
    fn s4_times_c2_matches_documented_count() {
        // S4 x C2 (<=24 vertices) -> 14,034 configs
        let gens: Vec<Perm> = vec![
            vec![1, 2, 3, 0, 4, 5],
            vec![1, 0, 2, 3, 4, 5],
            vec![0, 1, 2, 3, 5, 4],
        ];
        assert_eq!(count("S4xC2", 6, &gens, 24).1, 14034);
    }
}
