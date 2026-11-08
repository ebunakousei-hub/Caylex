"""Combine reproducible before/after CSVs without making a universal speed claim."""
import argparse
import csv
from datetime import datetime, timezone
import json
from pathlib import Path
import platform


def read(path):
    return {row["case"]:row for row in csv.DictReader(path.read_text(encoding="utf-8-sig").splitlines())}


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--directory",type=Path,default=Path("docs/validation"))
    parser.add_argument("--output",type=Path,required=True)
    args=parser.parse_args()
    before=read(args.directory/"rust-bench-review-before-2026-11-08.csv")
    after=read(args.directory/"rust-bench-review-after-2026-11-08.csv")
    workloads_before=read(args.directory/"workloads-review-before-2026-11-08.csv")
    workloads_after=read(args.directory/"workloads-review-after-2026-11-08.csv")
    results=[]
    for name,old in before.items():
        new=after[name]
        if old["order"]!=new["order"]:
            raise RuntimeError("order mismatch")
        results.append(dict(name=name,kind="build",before_ns=int(old["build_median_ns"]),after_ns=int(new["build_median_ns"]),
                            before_relations=int(old["schreier_candidates"]),after_relations=int(new["schreier_candidates"]),
                            before_storage_bytes=int(old["storage_bytes_lower_bound"]),after_storage_bytes=int(new["storage_bytes_lower_bound"])))
    for name,old in workloads_before.items():
        new=workloads_after[name]
        if old["order"]!=new["order"]:
            raise RuntimeError("workload order mismatch")
        results.append(dict(name=name,kind=old["kind"],before_ns=int(old["median_ns"]),after_ns=int(new["median_ns"]),
                            before_nodes=int(old["nodes"]),after_nodes=int(new["nodes"]),
                            before_leaves=int(old["leaves"]),after_leaves=int(new["leaves"])))
    report=dict(timestamp_utc=datetime.now(timezone.utc).isoformat(),platform=platform.platform(),rust_toolchain="1.99.1 x86_64-pc-windows-gnu",
                repeats=7,method="Same release profile and shared workload harness; before and after run sequentially in separate processes.",
                caveats=["Seven-sample medians on one machine; no confidence interval or universal speed guarantee.",
                         "Before source is the pre-review snapshot; old reports are preserved.",
                         "Retained caches trade build time and memory for deep-query speed.",
                         "Orbit pruning uses only discovered generators that individually fix the prefix; it can visit more nodes."],results=results)
    args.output.parent.mkdir(parents=True,exist_ok=True)
    args.output.write_text(json.dumps(report,indent=2)+"\n",encoding="utf-8")
    print(json.dumps(report,indent=2))


if __name__=="__main__":
    main()
