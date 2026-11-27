//! Timing of `conjugacy_classes`, `automorphism_group` and `isomorphism`.
//! `cargo run --release -p caylex-search --example autgroup_scale -- <name>`
use caylex_bsgs::PermutationGroup;
use caylex_permutation::Permutation;
use caylex_search::{
    AutomorphismMethod, AutomorphismOptions, automorphism_group, conjugacy_classes, isomorphism,
};
use std::time::Instant;

fn perm(images: Vec<u32>) -> Permutation {
    Permutation::new(images).unwrap()
}
fn cycles(n: usize, cycles: &[&[u32]]) -> Permutation {
    let zero: Vec<Vec<u32>> = cycles
        .iter()
        .map(|c| c.iter().map(|&x| x - 1).collect())
        .collect();
    let refs: Vec<&[u32]> = zero.iter().map(Vec::as_slice).collect();
    Permutation::from_cycles(n, &refs).unwrap()
}
fn symmetric(n: usize) -> PermutationGroup {
    let mut t: Vec<u32> = (0..n as u32).collect();
    t.swap(0, 1);
    PermutationGroup::new(n, vec![perm((1..n as u32).chain([0]).collect()), perm(t)]).unwrap()
}
fn alternating(n: usize) -> PermutationGroup {
    let three = perm([1, 2, 0].into_iter().chain(3..n as u32).collect());
    let long = if n % 2 == 1 {
        perm((1..n as u32).chain([0]).collect())
    } else {
        perm([0].into_iter().chain(2..n as u32).chain([1]).collect())
    };
    PermutationGroup::new(n, vec![three, long]).unwrap()
}
fn mathieu12() -> PermutationGroup {
    PermutationGroup::new(
        12,
        vec![
            cycles(12, &[&[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]]),
            cycles(12, &[&[3, 7, 11, 8], &[4, 10, 5, 6]]),
            cycles(
                12,
                &[&[1, 12], &[2, 11], &[3, 6], &[4, 8], &[5, 9], &[7, 10]],
            ),
        ],
    )
    .unwrap()
}
fn mathieu24() -> PermutationGroup {
    PermutationGroup::new(
        24,
        vec![
            cycles(24, &[&(1..=23).collect::<Vec<u32>>()]),
            cycles(
                24,
                &[
                    &[3, 17, 10, 7, 9],
                    &[4, 13, 14, 19, 5],
                    &[8, 18, 11, 12, 23],
                    &[15, 20, 22, 21, 16],
                ],
            ),
            cycles(
                24,
                &[
                    &[1, 24],
                    &[2, 23],
                    &[3, 12],
                    &[4, 16],
                    &[5, 18],
                    &[6, 10],
                    &[7, 20],
                    &[8, 14],
                    &[9, 21],
                    &[11, 17],
                    &[13, 22],
                    &[15, 19],
                ],
            ),
        ],
    )
    .unwrap()
}
/// PSL(2, p) on the projective line (∞ = p).
fn psl2(p: u32) -> PermutationGroup {
    let inv = |x: u32| (1..p).find(|y| x * y % p == 1).unwrap();
    let t = perm(
        (0..=p)
            .map(|x| if x == p { p } else { (x + 1) % p })
            .collect(),
    );
    let s = perm(
        (0..=p)
            .map(|x| {
                if x == p {
                    0
                } else if x == 0 {
                    p
                } else {
                    (p - inv(x)) % p
                }
            })
            .collect(),
    );
    PermutationGroup::new(p as usize + 1, vec![t, s]).unwrap()
}
fn main() {
    let name = std::env::args().nth(1).unwrap_or_default();
    let g = match name.as_str() {
        "M12" => mathieu12(),
        "M24" => mathieu24(),
        s if s.starts_with("PSL2_") => psl2(s[5..].parse().unwrap()),
        s if s.starts_with("E") => {
            // C2^k on 2k points.
            let k: usize = s[1..].parse().unwrap();
            let generators = (0..k)
                .map(|i| {
                    let mut p: Vec<u32> = (0..2 * k as u32).collect();
                    p.swap(2 * i, 2 * i + 1);
                    perm(p)
                })
                .collect();
            PermutationGroup::new(2 * k, generators).unwrap()
        }
        s if s.starts_with('S') => symmetric(s[1..].parse().unwrap()),
        s if s.starts_with('A') => alternating(s[1..].parse().unwrap()),
        _ => panic!("unknown group {name}"),
    };
    // `METHOD=tuple` or `METHOD=partition` forces a search.
    let method = match std::env::var("METHOD").as_deref() {
        Ok("tuple") => AutomorphismMethod::TupleSearch,
        Ok("partition") => AutomorphismMethod::PartitionBacktrack,
        _ => AutomorphismMethod::Automatic,
    };
    let options = AutomorphismOptions::default().with_method(method);
    let t = Instant::now();
    let classes = conjugacy_classes(&g, &options).unwrap();
    let tc = t.elapsed().as_secs_f64();
    let t = Instant::now();
    let a = automorphism_group(&g, &options);
    let ta = t.elapsed().as_secs_f64();
    let (aut, out, points) = match &a {
        Ok(a) => (
            a.order().to_string(),
            a.outer_order().to_string(),
            a.points().len(),
        ),
        Err(e) => (format!("error: {e}"), String::new(), 0),
    };
    // Isomorphism with a relabelled copy.
    let n = g.degree();
    let sigma = perm((0..n as u32).rev().collect());
    let copy = PermutationGroup::new(
        n,
        g.generators()
            .map(|p| sigma.inverse().compose(p).unwrap().compose(&sigma).unwrap())
            .collect(),
    )
    .unwrap();
    let t = Instant::now();
    let iso = isomorphism(&g, &copy, &options).map(|i| i.is_some());
    let ti = t.elapsed().as_secs_f64();
    let peak = std::fs::read_to_string("/proc/self/status")
        .ok()
        .and_then(|s| {
            s.lines()
                .find(|l| l.starts_with("VmHWM:"))
                .and_then(|l| l.split_whitespace().nth(1)?.parse::<f64>().ok())
        })
        .map_or(f64::NAN, |kib| kib / 1024.0);
    let iso = match iso {
        Ok(true) => "yes".to_string(),
        Ok(false) => "no".to_string(),
        Err(e) => format!("error: {e}"),
    };
    println!(
        "| {name} | {n} | {} | {} | {tc:.3} | {points} | {aut} | {out} | {ta:.3} | {iso} | {ti:.3} | {peak:.0} |",
        g.order(),
        classes.len()
    );
}
