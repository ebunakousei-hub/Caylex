"""Measure the inactive-resource-check overhead against the frozen prior API audit."""
import csv
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import platform
import random
import shutil
import statistics
import subprocess
from benchmark_optimization import HARNESS, DATASET, build, sample, confidence, verify
from benchmark_review import affinity, digest, TOOLCHAIN
from gap_common import ROOT


def main():
    os.environ['CARGO_INCREMENTAL'] = '0'
    hashes = {p.name: digest(p) for p in HARNESS.iterdir() if p.name in ['Cargo.toml', 'Cargo.lock', 'main.rs', 'allocations.rs']}
    harness = ROOT/'.reference/optimization-harnesses'/hashlib.sha256(json.dumps(hashes, sort_keys=True).encode()).hexdigest()[:16]
    harness.mkdir(parents=True, exist_ok=True)
    for name in hashes:
        shutil.copy2(HARNESS/name, harness/name)
    roots = {'before': ROOT/'.reference/before-resource-audit-2026-11-10', 'after': ROOT}
    builds = {}
    for label, root in roots.items():
        builds[label] = build('resource-'+label+'-2026-11-10', root, harness)
        print('Built', label, flush=True)
    # Every compilation completes before the first calibration or timed trial.
    cpu = affinity(); rng = random.Random(20261110); results = []
    repeats = 15; target = 100_000_000
    for case in ['prefix:C257', 'prefix:C1021', 'transporter:C257', 'graph:cycle20', 'relative:regular12']:
        counts = {}
        for label, (binary, _) in builds.items():
            probe = sample(binary, case, 10)
            counts[label] = max(1, min(2_000_000, int(target/max(1, probe['ns_per_op']))))
            sample(binary, case, counts[label])
        samples = {label: [] for label in roots}
        for trial in range(repeats):
            labels = list(roots); rng.shuffle(labels)
            for label in labels:
                value = sample(builds[label][0], case, counts[label]); value['trial'] = trial
                samples[label].append(value)
        summary = {label: dict(median_ns=statistics.median(v['ns_per_op'] for v in values),
                               min_ns=min(v['ns_per_op'] for v in values), max_ns=max(v['ns_per_op'] for v in values))
                   for label, values in samples.items()}
        assert len({v['order'] for values in samples.values() for v in values}) == 1
        assert samples['before'][0].get('metrics') == samples['after'][0].get('metrics')
        result = dict(case=case, samples=samples, summary=summary,
                      speedup=summary['before']['median_ns']/summary['after']['median_ns'],
                      paired_ratio_bootstrap_95=confidence(samples['before'], samples['after'], rng))
        results.append(result)
        print(case, {k: round(v['median_ns'], 1) for k, v in summary.items()}, flush=True)
    report = dict(passed=True, timestamp_utc=datetime.now(timezone.utc).isoformat(), platform=platform.platform(),
                  processor=platform.processor(), logical_cpu=cpu,
                  rustc=subprocess.check_output(['rustc', TOOLCHAIN, '-Vv'], encoding='utf-8'),
                  harness_root=str(harness), harness_sha256=hashes, dataset_sha256=digest(DATASET),
                  measurement_script_sha256=digest(Path(__file__)), repeats=repeats, target_batch_ms=100,
                  builds={label: {'timing': meta} for label, (_, meta) in builds.items()}, results=results,
                  caveats=['No active resource scope; this measures the fast path overhead only.',
                           'Single pinned logical CPU and session; identical Release harness, randomized interleaved batches.',
                           'Startup and fixture setup excluded; allocation and destruction during operations included.',
                           'Raw process-memory peaks are in samples; not operation-only live memory.',
                           'Bootstrap interval describes session variation; no universal performance claim.'])
    verify(report)
    path = ROOT/'docs/validation/resource-guard-2026-11-10.json'
    path.write_text(json.dumps(report, indent=2)+'\n', encoding='utf-8')
    with path.with_suffix('.csv').open('w', newline='', encoding='utf-8') as stream:
        writer = csv.writer(stream); writer.writerow(['case', 'version', 'median_ns', 'min_ns', 'max_ns', 'speedup_before_over_after'])
        for result in results:
            for label, value in result['summary'].items():
                writer.writerow([result['case'], label, value['median_ns'], value['min_ns'], value['max_ns'], result['speedup']])


if __name__ == '__main__':
    main()
