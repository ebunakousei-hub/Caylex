"""Compare internal timings against GAP for identical JSON generators.

Run cargo bench --bench engine first and pass its CSV stdout with --rust-csv.
Both systems exclude startup/input parsing and time fresh, exact BSGS builds.
Membership uses the product of the listed generators, 1000 times per batch.
"""
import argparse
import csv
from datetime import datetime, timezone
import hashlib
import json
import platform
from pathlib import Path
import statistics

from cases import benchmark_cases, compose, identity
from gap_common import ROOT, find_gap, gap_group, gap_permutation, records, run_gap


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--gap")
    parser.add_argument("--rust-csv", type=Path, required=True)
    parser.add_argument("--repeats", type=int, default=7)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    if args.repeats < 1:
        parser.error("--repeats must be positive")
    rust = list(csv.DictReader(args.rust_csv.read_text(encoding="utf-8-sig").splitlines()))
    rust = {r["case"]: r for r in rust}
    cases = benchmark_cases()
    script = ['Print("@@META ", [GAPInfo.Version], "\\n");;']
    script += ['if not IsBound(NanosecondsSinceEpoch) then Error("GAP nanosecond clock required"); fi;;']
    for i, case in enumerate(cases):
        gens = case["generators"]
        query = identity(case["degree"])
        for g in gens:
            query = compose(query, g)
        script += [f'gens:=GeneratorsOfGroup({gap_group(gens)});;',
                   'G:=Group(gens);; StabChain(G,rec(random:=1000));;',
                   'builds:=[];;',
                   f'for r in [1..{args.repeats}] do',
                   't:=NanosecondsSinceEpoch(); G:=Group(gens); S:=StabChain(G,rec(random:=1000));',
                   'Add(builds,NanosecondsSinceEpoch()-t); od;;',
                   # StabChain with explicit options returns a chain without
                   # caching it on G. Reuse that exact chain for query timing.
                   'SetStabChainMutable(G,StructuralCopy(S));;',
                   f'q:={gap_permutation(query)};;',
                   'if not q in G then Error("positive query rejected"); fi;;',
                   'queries:=[];;',
                   f'for r in [1..{args.repeats}] do',
                   't:=NanosecondsSinceEpoch(); for j in [1..1000] do found:=q in G; od;',
                   'Add(queries,QuoInt(NanosecondsSinceEpoch()-t,1000)); od;;',
                   f'Print("@@BENCH [{i},",Size(G),",",builds,",",queries,"]\\n");;']
    output = run_gap(find_gap(args.gap), "\n".join(script))
    gap_rows = records(output, "@@BENCH ")
    if len(gap_rows) != len(cases):
        raise RuntimeError("missing GAP benchmark records")
    results = []
    for i, order, builds, queries in gap_rows:
        case = cases[i]
        r = rust[case["name"]]
        if str(order) != r["order"]:
            raise AssertionError(f'order mismatch for {case["name"]}')
        if int(r["degree"]) != case["degree"] or int(r["repeats"]) != args.repeats:
            raise AssertionError("Rust degree/repeat count differs from GAP benchmark")
        results.append(dict(name=case["name"], degree=case["degree"], order=str(order),
                            rust_build_ns=int(r["build_median_ns"]), gap_build_ns=statistics.median(builds),
                            rust_membership_ns=int(r["membership_median_ns"]), gap_membership_ns=statistics.median(queries),
                            rust_storage_bytes_lower_bound=int(r["storage_bytes_lower_bound"]),
                            rust_peak_transversal_cache_bytes=int(r["peak_transversal_cache_bytes"]),
                            gap_build_samples_ns=builds, gap_membership_samples_ns=queries))
    report = dict(timestamp_utc=datetime.now(timezone.utc).isoformat(), platform=platform.platform(),
                  processor=platform.processor(), gap_version=records(output, "@@META ")[0][0],
                  repeats=args.repeats, gap_random_seed=20261108, gap_chain_options=dict(random=1000),
                  dataset_sha256=hashlib.sha256((ROOT/"datasets/benchmark_groups.json").read_bytes()).hexdigest(),
                  caveats=["One machine/session; startup and parsing excluded; no universal speed claim.",
                           "Rust Instant and GAP NanosecondsSinceEpoch use different elapsed-time clocks.",
                           "Membership uses one positive generator-product query, not a broad distribution.",
                           "GAP generic dispatch and interpreted loop overhead are included in query batches.",
                           "Storage includes retained transversal tables; allocator/hash overhead and process RSS are excluded.",
                           "GAP uses exact verification (random:=1000), with seeded randomized construction at higher degrees."],
                  results=results)
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(report, indent=2)+"\n", encoding="utf-8")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
