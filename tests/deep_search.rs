//! The search walks its tree with an explicit stack. A recursive walk used
//! one call frame per level of the path (as long as the base), so the
//! edgeless graph on 1500 vertices overflowed the 1 MiB main-thread stack of
//! Windows and aborted the process instead of returning a result.
use caylex::{Graph, SearchConfig};

/// Release only: debug builds audit the certified `Sym(n)` with the full
/// `verify` (about `n^5` image lookups), which dwarfs the search itself.
#[test]
#[cfg_attr(debug_assertions, ignore)]
fn a_path_as_long_as_the_degree_fits_a_one_mebibyte_stack() {
    // About n^2/2 nodes: above the default node limit, which is lifted.
    let n = 2000;
    let config = SearchConfig {
        node_limit: u64::MAX,
        ..SearchConfig::default()
    };
    let worker = std::thread::Builder::new()
        .stack_size(1 << 20)
        .spawn(move || {
            let graph = Graph::new(vec![0; n], &[]).unwrap();
            let result = graph.analyze(config).unwrap();
            let mut factorial = caylex::GroupOrder::one();
            for k in 2..=n as u32 {
                factorial.multiply(k);
            }
            assert_eq!(result.automorphisms.order(), factorial);
            assert!(result.stats.nodes >= n as u64 - 1);
        })
        .unwrap();
    worker
        .join()
        .expect("the search must not overflow its stack");
}
