# Kernel optimizations — 2026-11-08

## Implemented changes

1. BSGS order checks run initially and only after actual orbit growth. `orbit_extensions` now counts level updates that increase orbit length. Rebasing seeds residues without retaining redundant original root generators; fresh construction/adjoining retains original seed trees to avoid extra Schreier candidates.
2. Schreier scratch buffers survive residue insertion. Arena lookup precedes allocation, validation and copy-on-write, so existing residues reuse their generator IDs. New permutations use a stack `[u64; 4]` validation bitset through degree 256, and a packed heap bitset above that. Fresh retained generators still own their image allocation and undergo validation.
3. Strip and identity detection share one traversal for membership sifting, including the last edge of uncached tree paths. Const generics omit the identity reduction where it is unnecessary.
4. Permutation powers use cycle lengths and shifts in O(n), with the output array also serving as the visited set. Nonempty results need one image allocation; exponents 0, 1 and -1 have direct paths. Signed extremes are supported.
5. The first leaf trace is copied once and shared between symmetry and canonical references. The redundant search-best trace is removed. Leaf comparison uses the incremental comparator plus a length comparison. `RBase.trace` remains a public Vec and is populated by ownership transfer for session preparation and returned results.
6. Orbit search marks use epochs. Unmerged frames reset in O(1); merged frames restore structural arrays, and epoch overflow performs an explicit mark clear. This uses a u64 mark per vertex instead of a boolean.
7. Nonuniform two-vertex cells use one conditional swap and direct splitting, preserving position maps and rollback.
8. Graph certificates use inverse canonical positions and CSR neighbors to set packed upper-triangle bits directly. Existing MSB-first packing, padding, append semantics and canonical code version 5 are preserved.

## Validation

- Toolchain: Rust 1.99.1, `stable-x86_64-pc-windows-gnu`. The default MSVC toolchain lacked `link.exe`.
- Workspace debug tests passed during implementation. Final release test log: `tests-kernels-release-2026-11-08.txt`.
- Clippy with `--all-targets -- -D warnings` and rustfmt checks for the changed crates/files.
- Regression coverage includes stack/heap validation boundaries, powers versus independent repeated squaring including i64 extremes, trace rollback versus full comparisons, reference trace visibility during preparation and in returned results, orbit reset/merge/epoch overflow, two-vertex split rollback, and CSR certificates versus pairwise adjacency through 129 vertices.
- Existing exhaustive small-group/graph, cache/tree, incremental insertion, rebase, factorization, transporter and canonicalization tests remain enabled.

## Benchmark method and limitations

The initial sources did not compile because Search::leaf called the undefined canonical_leaf_without_symmetry method. Both comparison binaries include the same minimal repair: reject a nonaligned symmetry candidate while continuing canonical leaf evaluation. The before binary otherwise uses the original kernels. Original source copies are under target/kernels-original; before binaries are under target/kernels-before-bin.

Unchanged engine, workloads and audit2 harnesses were built with release/thin LTO/codegen-units=1. Five rounds used 101 timed samples per case, with the before/after process order alternating and no concurrent build. The table reports the median of the five round medians. The JSON retains all round measurements and executable SHA-256 hashes; CSV files contain the final round.

All compared orders, statuses, node counts and leaf counts matched. Timing varies with scheduling, allocator/cache state and code layout. Several workloads show small slowdowns; this is not a claim that every operation is faster. GAP was not rerun. The colors1024-build path itself was unchanged, so its timing difference also illustrates run-to-run variation.

| Case | Metric | Before (ns) | After (ns) | Before / after |
|---|---|---:|---:|---:|
| C14-intersection | median_ns | 10,600 | 10,700 | 0.99x |
| C14-normalizer | median_ns | 16,000 | 14,800 | 1.08x |
| colors1024-build | median_ns | 29,900 | 26,000 | 1.15x |
| colors1024-analyze | median_ns | 214,500 | 119,100 | 1.80x |
| C257-deep-positive | median_ns | 75 | 80 | 0.94x |
| C257-deep-mixed | median_ns | 58 | 60 | 0.97x |
| A16-nonprefix-stabilizer | median_ns | 43,800 | 33,300 | 1.32x |
| edgeless-10 | median_ns | 34,900 | 39,000 | 0.89x |
| cycle-20 | median_ns | 10,800 | 10,000 | 1.08x |
| regular-12 | median_ns | 9,200 | 9,900 | 0.93x |
| grid-4x4 | median_ns | 8,000 | 8,100 | 0.99x |
| S12 | build_median_ns | 13,800 | 13,400 | 1.03x |
| S12 | membership_median_ns | 16 | 13 | 1.23x |
| S24 | build_median_ns | 65,700 | 65,100 | 1.01x |
| S24 | membership_median_ns | 23 | 22 | 1.05x |
| A16 | build_median_ns | 23,000 | 23,200 | 0.99x |
| A16 | membership_median_ns | 38 | 35 | 1.09x |
| C257 | build_median_ns | 18,100 | 18,400 | 0.98x |
| C257 | membership_median_ns | 66 | 68 | 0.97x |
| D128 | build_median_ns | 92,900 | 94,400 | 0.98x |
| D128 | membership_median_ns | 136 | 130 | 1.05x |
| S8^3 | build_median_ns | 53,900 | 59,200 | 0.91x |
| S8^3 | membership_median_ns | 45 | 40 | 1.12x |

Raw data: [kernels-benchmark-2026-11-08.json](kernels-benchmark-2026-11-08.json).
