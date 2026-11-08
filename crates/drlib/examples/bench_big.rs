use rust_drlib::analyse::{AnalyseOpts, analyse};
use rust_drlib::aut::automorphism_group;
use rust_drlib::copies::{Probe, copies_through};
use rust_drlib::graph::Graph;
use std::time::Instant;

fn main() {
    let n: usize = std::env::args()
        .nth(1)
        .and_then(|s| s.parse().ok())
        .unwrap_or(4000);
    let mut b = Graph::empty(n);
    for i in 0..n {
        for d in [1usize, 2] {
            b.add_edge(i, (i + d) % n);
        }
    }
    let p = Probe::new(&Graph::complete(3)).unwrap();
    let t = Instant::now();
    let a = automorphism_group(&b, None);
    println!("aut: {:?} order {}", t.elapsed(), a.order());
    let t = Instant::now();
    let orbs = a.orbits();
    println!("orbits: {:?} ({} orbits)", t.elapsed(), orbs.len());
    let t = Instant::now();
    let c = copies_through(&p, &b, 0);
    println!("copies_through: {:?} = {}", t.elapsed(), c);
    let t = Instant::now();
    let r = analyse(&p, &b, &AnalyseOpts { aut: Some(a) });
    println!("analyse (aut given): {:?} T={}", t.elapsed(), r.t);
}
