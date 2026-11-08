"""Collect the audit3 comparison of frozen/prebuilt before and after binaries."""
import argparse
from datetime import datetime, timezone
import json
from pathlib import Path
import platform

from compare_audit2 import rows, sha256, source_digest
from gap_common import ROOT


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--directory",type=Path,default=ROOT/"docs/validation")
    parser.add_argument("--snapshot",type=Path,default=ROOT/".reference/before-audit3")
    parser.add_argument("--artifacts",type=Path,default=ROOT/"target/audit3-bench-artifacts.json")
    parser.add_argument("--repeats",type=int,default=31)
    parser.add_argument("--output",type=Path,required=True)
    args=parser.parse_args()
    results,inputs,harnesses=[],{},{}
    for bench in ["engine","workloads","audit2"]:
        relative=Path("benches")/f"{bench}.rs"
        require=sha256(ROOT/relative)
        if require!=sha256(args.snapshot/relative):raise ValueError(f"different harness: {bench}")
        harnesses[relative.as_posix()]=require
        data=[]
        for phase in ["before","after"]:
            path=args.directory/f"{bench}-audit3-{phase}-2026-11-08.csv"
            inputs[path.name]=sha256(path);data.append(rows(path))
        old,new=data
        if old.keys()!=new.keys():raise ValueError("different cases")
        for name,before in old.items():
            after=new[name]
            if before['order']!=after['order']:raise ValueError(f"different result: {name}")
            for row in [before,after]:
                if len(row.get('samples_ns',range(row.get('repeats',0))))!=args.repeats:
                    raise ValueError(f"different repeat count: {name}")
            fields=['build_median_ns','membership_median_ns'] if bench=='engine' else ['median_ns']
            results.append(dict(case=name,harness=bench,before=before,after=after,
                                before_over_after={f:before[f]/after[f] for f in fields}))
    artifacts=json.loads(args.artifacts.read_text(encoding='utf-8'))
    for artifact in artifacts:
        if sha256(Path(artifact['executable']))!=artifact['sha256']:raise ValueError('binary changed')
    report=dict(timestamp_utc=datetime.now(timezone.utc).isoformat(),platform=platform.platform(),
                toolchain='rustc 1.99.1 Windows GNU; release; thin LTO; codegen-units=1',repeats=args.repeats,
                method='Same harness and inputs; prebuilt before/after executables run sequentially per harness, without concurrent builds or GAP. Untimed warmup and 31-sample medians.',
                reference_audit_sha256=sha256(args.snapshot/'audit-report.md'),
                source_sha256=dict(before=source_digest(args.snapshot),after=source_digest(ROOT)),
                shared_harness_sha256=harnesses,csv_sha256=inputs,artifacts=artifacts,
                caveats=['Elapsed timings are sensitive to scheduling, cache, allocator, CPU state and code layout; no confidence interval or universal speed claim.',
                         'Both versions complete these cases. Canonical codes use different versions and are not compared byte-for-byte; group orders agree.',
                         'Array payload and peak transversal payload are not Vec capacity, allocator overhead or process RSS.',
                         'The colors1024-build order column denotes graph degree.',
                         'Search timings include group preparation and final result group construction.'],results=results)
    args.output.parent.mkdir(parents=True,exist_ok=True)
    args.output.write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8')
    print(f'Compared {len(results)} cases: {args.output}')


if __name__=='__main__':main()
