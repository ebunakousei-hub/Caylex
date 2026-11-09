"""Isolated, interleaved before/after timing plus separate allocation probes."""
import argparse
import csv
import hashlib
from datetime import datetime, timezone
import json
import os
from pathlib import Path
import platform
import random
import shutil
import statistics
import subprocess

from benchmark_review import affinity, digest, tree, TOOLCHAIN
from gap_common import ROOT, find_gap, gap_permutation, records, run_gap
from cases import compose, identity

HARNESS = ROOT / 'benchmarks/optimization'
DATASET = ROOT / 'datasets/benchmark_groups.json'
BEFORE = ROOT / '.reference/before-optimization-2026-11-09'
CASES = [f'{op}:{g["name"]}' for g in json.loads(DATASET.read_text()) for op in ['build', 'member']]
CASES += ['build:denseS6', 'prefix:C257', 'prefix:C1021', 'transporter:C257',
          'stabilizer:A16', 'normalizer:blocks6', 'graph:edgeless10', 'graph:edgeless32',
          'graph:edgeless64', 'graph:complete10', 'graph:complete32', 'graph:intransitive24',
          'graph:cycle20', 'graph:grid4', 'relative:regular12']


def build(label, root, harness, allocation=False):
    runner = ROOT / f'.reference/optimization-runners/{harness.name}/{label}'
    runner.mkdir(parents=True, exist_ok=True)
    manifest = (harness / 'Cargo.toml').read_text().replace('path = "../.."', 'path = ' + json.dumps(root.as_posix()))
    manifest = manifest.replace('path = "main.rs"', 'path = ' + json.dumps((harness / 'main.rs').as_posix()))
    (runner / 'Cargo.toml').write_text(manifest, encoding='utf-8')
    target = runner / ('target-alloc' if allocation else 'target')
    command = ['cargo', TOOLCHAIN, 'build', '--release', '--offline', '--manifest-path', str(runner / 'Cargo.toml'), '--target-dir', str(target)]
    if allocation:
        command += ['--features', 'allocation-counting']
    subprocess.run(command, cwd=ROOT, check=True, capture_output=True)
    binary = target / 'release/caylex-optimization.exe'
    return binary, dict(root=str(root), source_sha256=tree(root), command=command,
                        manifest=str(runner/'Cargo.toml'), runner_manifest_sha256=digest(runner/'Cargo.toml'),
                        runner_lock_sha256=digest(runner/'Cargo.lock'), binary=str(binary), binary_sha256=digest(binary))


def sample(binary, case, iterations):
    return json.loads(subprocess.check_output([str(binary), case, str(iterations), str(DATASET)], encoding='utf-8'))


def confidence(a, b, rng):
    # Pair by randomized interleaved trial; bootstrap the median time ratio.
    ratios = [x['ns_per_op']/y['ns_per_op'] for x, y in zip(a, b)]
    draws = sorted(statistics.median(rng.choices(ratios, k=len(ratios))) for _ in range(5000))
    return [draws[125], draws[4874]]


def gap_timings(target_ms, repeats):
    script = ['Print("@@META ",[GAPInfo.Version],"\\n");;', '''Bench:=function(f) local one,k,t,r,j,samples;
f();t:=NanosecondsSinceEpoch();f();one:=Maximum(1,NanosecondsSinceEpoch()-t);
k:=Minimum(1000000,Maximum(1,QuoInt(TARGET,one)));samples:=[];
for r in [1..REPEATS] do t:=NanosecondsSinceEpoch();for j in [1..k] do f();od;Add(samples,NanosecondsSinceEpoch()-t);od;
return [k,samples];end;;'''.replace('TARGET', str(target_ms*1_000_000)).replace('REPEATS', str(repeats))]
    for case in json.loads(DATASET.read_text()):
        gens = case['generators']
        query = identity(case['degree'])
        for g in gens:
            query = compose(query, g)
        script += [f'gens:=[{",".join(map(gap_permutation,gens))}];;',
                   'Build:=function() local g;g:=Group(gens);return StabChain(g,rec(random:=1000));end;;',
                   f'Print("@@TIME [\\"build:{case["name"]}\\",",Bench(Build),"]\\n");;',
                   'G:=Group(gens);;S:=StabChain(G,rec(random:=1000));;SetStabChainMutable(G,StructuralCopy(S));;',
                   f'q:={gap_permutation(query)};;',
                   f'Print("@@TIME [\\"member:{case["name"]}\\",",Bench(function() return q in G;end),"]\\n");;']
    output = run_gap(find_gap(), '\n'.join(script), timeout=180)
    results = {case: dict(iterations=n, samples_total_ns=times, median_ns=statistics.median(t/n for t in times),
                          min_ns=min(times)/n, max_ns=max(times)/n) for case, (n, times) in records(output, '@@TIME ')}
    assert len(results) == 12
    return dict(version=records(output, '@@META ')[0][0], script='\n'.join(script), results=results,
                caveats=['Same logical CPU and session, after Rust trials; independent calibrated batches.',
                         'Fresh GAP Group + StabChain construction, prepared-group membership. Rust construction includes input clone.',
                         'Dispatch, clock overhead, interpreted batch loop, allocator and garbage collector differ.',
                         'Graph/search operations and GAP memory omitted; no claim of universal performance superiority.'])


def verify(report):
    assert report['passed']
    harness = Path(report.get('harness_root', HARNESS))
    assert report['harness_sha256'] == {p.name: digest(p) for p in harness.iterdir() if p.name in ['Cargo.toml', 'Cargo.lock', 'main.rs', 'allocations.rs']}
    assert report['dataset_sha256'] == digest(DATASET)
    for build_meta in report['builds'].values():
        for meta in build_meta.values():
            assert tree(Path(meta['root'])) == meta['source_sha256'], meta['root']
            assert digest(Path(meta['binary'])) == meta['binary_sha256']
            assert digest(Path(meta['manifest'])) == meta['runner_manifest_sha256']
            assert digest(Path(meta['manifest']).with_name('Cargo.lock')) == meta['runner_lock_sha256']


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--stage', choices=['before', 'prefix', 'lazy', 'graph', 'cyclic', 'final'], required=True)
    parser.add_argument('--repeats', type=int, default=11)
    parser.add_argument('--target-ms', type=int, default=80)
    parser.add_argument('--cases', nargs='+', choices=CASES)
    parser.add_argument('--gap', action='store_true', help='Compare equivalent group construction/membership after the Rust trials')
    parser.add_argument('--include-graph-stage', action='store_true', help='Also compare the frozen pre-certificate graph implementation')
    args = parser.parse_args()
    assert args.repeats >= 5 and args.target_ms > 0
    os.environ['CARGO_INCREMENTAL'] = '0'
    hashes = {p.name: digest(p) for p in HARNESS.iterdir() if p.name in ['Cargo.toml', 'Cargo.lock', 'main.rs', 'allocations.rs']}
    harness = ROOT/'.reference/optimization-harnesses'/hashlib.sha256(json.dumps(hashes, sort_keys=True).encode()).hexdigest()[:16]
    harness.mkdir(parents=True, exist_ok=True)
    for name in hashes:
        shutil.copy2(HARNESS/name, harness/name)
    roots = {'before': BEFORE}
    if args.include_graph_stage:
        roots['graph'] = ROOT/'.reference/optimization-graph-2026-11-09'
    if args.stage != 'before':
        root = ROOT
        if args.stage != 'final':
            from validate_v5 import sources
            root = ROOT / f'.reference/optimization-{args.stage}-2026-11-09'
            root.mkdir(parents=True, exist_ok=True)
            for relative in sources():
                target = root / relative
                if target.exists():
                    assert digest(target) == digest(ROOT/relative), 'stage snapshot already exists with different source'
                else:
                    target.parent.mkdir(parents=True, exist_ok=True)
                    shutil.copy2(ROOT/relative, target)
        roots[args.stage] = root
    builds = {}
    for label, root in roots.items():
        builds[label] = {'timing': build(label, root, harness), 'allocation': build(label, root, harness, True)}
        print('Built', label, flush=True)
    # No compilation, profiling or other heavy work after this point.
    cpu = affinity()
    rng = random.Random(20261109)
    results = []
    for case in args.cases or CASES:
        iterations = {}
        for label in roots:
            binary = builds[label]['timing'][0]
            probe = sample(binary, case, 10)
            iterations[label] = max(1, min(2_000_000, int(args.target_ms*1e6/max(1, probe['ns_per_op']))))
            sample(binary, case, iterations[label])  # full batch warmup, excluded
        samples = {label: [] for label in roots}
        for trial in range(args.repeats):
            labels = list(roots)
            rng.shuffle(labels)
            for label in labels:
                result = sample(builds[label]['timing'][0], case, iterations[label])
                result['trial'] = trial
                samples[label].append(result)
        allocations = {label: [sample(builds[label]['allocation'][0], case, 1) for _ in range(3)] for label in roots}
        orders = {x['order'] for values in samples.values() for x in values}
        assert len(orders) == 1, (case, orders)
        summary = {}
        for label, values in samples.items():
            times = [x['ns_per_op'] for x in values]
            summary[label] = dict(median_ns=statistics.median(times), min_ns=min(times), max_ns=max(times),
                                  median_peak_private_commit_bytes=statistics.median(x['memory']['peak_private_commit_bytes'] for x in values),
                                  median_peak_working_set_bytes=statistics.median(x['memory']['peak_working_set_bytes'] for x in values),
                                  metrics=values[0].get('metrics'), allocations=allocations[label][0]['allocations'])
            assert all(x['allocations'] == allocations[label][0]['allocations'] for x in allocations[label])
        entry = dict(case=case, order=orders.pop(), summary=summary, samples=samples, allocation_probes=allocations)
        if args.stage != 'before':
            entry['speedup'] = summary['before']['median_ns']/summary[args.stage]['median_ns']
            entry['paired_ratio_bootstrap_95'] = confidence(samples['before'], samples[args.stage], rng)
            if args.include_graph_stage:
                entry['speedup_vs_graph_stage'] = summary['graph']['median_ns']/summary[args.stage]['median_ns']
                entry['vs_graph_stage_bootstrap_95'] = confidence(samples['graph'], samples[args.stage], rng)
        results.append(entry)
        print(case, {k: round(v['median_ns']) for k, v in summary.items()}, flush=True)
    gap = gap_timings(args.target_ms, args.repeats) if args.gap else None
    report = dict(passed=True, stage=args.stage, timestamp_utc=datetime.now(timezone.utc).isoformat(),
                  platform=platform.platform(), processor=platform.processor(), logical_cpu=cpu,
                  rustc=subprocess.check_output(['rustc', TOOLCHAIN, '-Vv'], encoding='utf-8'),
                  harness_root=str(harness), harness_sha256=hashes,
                  dataset_sha256=digest(DATASET), repeats=args.repeats, target_batch_ms=args.target_ms,
                  builds={label: {kind: meta for kind, (_, meta) in variants.items()} for label, variants in builds.items()},
                  measurement_script_sha256=digest(Path(__file__)), measurement_command=['python', '-X', 'utf8', *os.sys.argv],
                  gap=gap, results=results, caveats=[
                      'Single machine and session; timing binaries have no allocation instrumentation.',
                      'Single pinned logical CPU, fresh process per sample, fixture setup excluded; warmup and timed allocations/destruction included.',
                      '11 interleaved trials by default; 95% paired bootstrap interval describes session variation, not independent-machine confidence.',
                      'Process memory peaks include fixture setup, warmup and allocator high water; not allocation payload or operation-only RSS.',
                      'Allocation counts and cumulative requested bytes (including realloc) are three separate untimed one-operation probes, not live or peak bytes.',
                      'Each build and each harness is retained with source/manifest/lock/binary SHA256; no compilation during trials.'])
    verify(report)
    output = ROOT/f'docs/validation/optimization-{args.stage}-2026-11-09.json'
    output.write_text(json.dumps(report, indent=2)+'\n', encoding='utf-8')
    with output.with_suffix('.csv').open('w', newline='', encoding='utf-8') as stream:
        writer = csv.writer(stream)
        writer.writerow(['case', 'version', 'median_ns', 'min_ns', 'max_ns', 'peak_private_commit_bytes', 'peak_working_set_bytes', 'allocation_calls', 'requested_bytes', 'nodes', 'leaves', 'speedup_vs_before'])
        for item in results:
            for label, s in item['summary'].items():
                m = s['metrics'] or {}
                writer.writerow([item['case'], label, s['median_ns'], s['min_ns'], s['max_ns'], s['median_peak_private_commit_bytes'], s['median_peak_working_set_bytes'], s['allocations']['allocation_calls_including_realloc'], s['allocations']['requested_bytes_including_realloc'], m.get('nodes'), m.get('leaves'), item['summary']['before']['median_ns']/s['median_ns']])


if __name__ == '__main__':
    main()

