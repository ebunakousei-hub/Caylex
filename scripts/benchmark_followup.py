"""Interleaved before/after timing of the follow-up round (0.6.6): small-group and long-base chain costs, digraph structure.

Two source trees are compiled against one harness (benchmarks/followup): the
tree before this round (0.6.5) and the current tree. Every sample is a fresh
process pinned to one logical CPU; versions alternate in random order inside
each trial. Allocation counts come from separate untimed binaries.
"""
import argparse
import csv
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
from gap_common import ROOT

HARNESS = ROOT/'benchmarks/followup'
HARNESS_FILES = ['Cargo.toml', 'Cargo.lock', 'main.rs', 'allocations.rs']
ROOTS = {
    'before': ROOT/'.reference/before-followup-2026-11-16',
    'final': ROOT,
}
# Both trees have every API the harness uses (built with `new-api`).
MODES = ['generic', 'structural', 'chain-structural', 'chain-generic', 'member', 'iso', 'noniso', 'realize', 'op',
         'digraph-generic', 'digraph-structural']
VERSIONS = {mode: ['before', 'final'] for mode in MODES}
# The structural path of coloured digraphs exists only in the current tree.
VERSIONS['digraph-structural'] = ['final']
PAIR_CASES = ['gnp64', 'gnp128-sparse', 'cubic64', '4regular48', 'Q5', 'Paley29', 'cycle20', 'torus5x5',
              '16xC5', '6xPetersen', 'C4..C11', '4xK33+4xprism3', 'star40', 'C7[4K1]', 'cograph64', 'tree128']
REALIZE_CASES = ['gnp32', 'gnp64', 'cubic32', 'Petersen', 'Q5', 'Paley29', 'grid6x6', 'torus5x5', 'cycle20',
                 '8xC5', '6xPetersen', 'C4..C11', '4xK33+4xprism3', 'star40', 'K8.8.8', 'C7[4K1]', 'cograph32', 'tree64']


def build(label, root, allocation=False, series='', digraph_api=True, baseline_digraph=False):
    runner = ROOT/'.reference/followup-runners'/series/label
    runner.mkdir(parents=True, exist_ok=True)
    manifest = (HARNESS/'Cargo.toml').read_text(encoding='utf-8')
    manifest = manifest.replace('path = "../.."', 'path = '+json.dumps(root.as_posix()))
    manifest = manifest.replace('path = "main.rs"', 'path = '+json.dumps((HARNESS/'main.rs').as_posix()))
    (runner/'Cargo.toml').write_text(manifest, encoding='utf-8')
    if not (runner/'Cargo.lock').exists():
        (runner/'Cargo.lock').write_bytes((HARNESS/'Cargo.lock').read_bytes())
    features = ['new-api']+(['digraph-api'] if digraph_api and (label != 'before' or baseline_digraph) else [])+(['allocation-counting'] if allocation else [])
    target = runner/('target-alloc' if allocation else 'target')
    command = ['cargo', TOOLCHAIN, 'build', '--release', '--offline', '--manifest-path', str(runner/'Cargo.toml'), '--target-dir', str(target)]
    if features:
        command += ['--features', ','.join(features)]
    result = subprocess.run(command, cwd=ROOT, capture_output=True, text=True, encoding='utf-8', errors='replace')
    if result.returncode:
        raise RuntimeError(label+'\n'+result.stdout+result.stderr)
    binary = target/'release/caylex-followup.exe'
    return binary, dict(root=str(root), source_sha256=tree(root), command=command, manifest=str(runner/'Cargo.toml'),
                        runner_manifest_sha256=digest(runner/'Cargo.toml'), runner_lock_sha256=digest(runner/'Cargo.lock'),
                        binary=str(binary), binary_sha256=digest(binary))


def sample(binary, case, iterations, mode):
    return json.loads(subprocess.check_output([str(binary), case, str(iterations), mode], encoding='utf-8', timeout=180))


def ac_line_status():
    if os.name != 'nt':
        return None
    import ctypes as c

    class PowerStatus(c.Structure):
        _fields_ = [('ac_line', c.c_ubyte), ('battery_flag', c.c_ubyte),
                    ('battery_percent', c.c_ubyte), ('battery_saver', c.c_ubyte),
                    ('battery_life', c.c_uint32), ('full_life', c.c_uint32)]

    status = PowerStatus()
    if not c.WinDLL('kernel32').GetSystemPowerStatus(c.byref(status)):
        return None
    return {0: 'battery', 1: 'AC', 255: 'unknown'}.get(status.ac_line)


def interval(a, b, rng):
    """95% bootstrap interval of the median paired time ratio a/b."""
    ratios = [x['ns_per_op']/y['ns_per_op'] for x, y in zip(a, b)]
    draws = sorted(statistics.median(rng.choices(ratios, k=len(ratios))) for _ in range(5000))
    return [draws[125], draws[4874]]


def verify(report):
    assert report['passed']
    assert report['harness_sha256'] == {name: digest(HARNESS/name) for name in HARNESS_FILES}
    for variants in report['builds'].values():
        for meta in variants.values():
            assert tree(Path(meta['root'])) == meta['source_sha256'], meta['root']
            assert digest(Path(meta['binary'])) == meta['binary_sha256']
            assert digest(Path(meta['manifest'])) == meta['runner_manifest_sha256']
            assert digest(Path(meta['manifest']).with_name('Cargo.lock')) == meta['runner_lock_sha256']


def sparse_module_reference(series):
    """Freeze an otherwise identical engine that always uses CSR refinement."""
    reference = ROOT/'.reference/followup-runners'/series/'sparse-source'
    names = list(tree(ROOT)) + [p.relative_to(ROOT) for p in (ROOT/'benches').glob('*.rs')]
    for name in names:
        source, target = ROOT/name, reference/name
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(source, target)
    modules = reference/'crates/caylex-graph/src/structural/modules.rs'
    source = modules.read_text(encoding='utf-8')
    dispatch = '(view.n() <= 64).then('
    assert source.count(dispatch) == 1
    modules.write_text(source.replace(dispatch, '(view.n() == 0).then('), encoding='utf-8')
    return reference


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--repeats', type=int, default=9)
    parser.add_argument('--target-ms', type=int, default=40)
    parser.add_argument('--date', default=datetime.now().date().isoformat())
    parser.add_argument('--modes', nargs='+', choices=list(VERSIONS), default=list(VERSIONS))
    parser.add_argument('--filter', help='Only cases whose family or name contains this text')
    parser.add_argument('--series', default='', help='Artifact suffix and runner directory for this run')
    parser.add_argument('--compare-module-kernel', action='store_true', help='Also time CSR-only module refinement for structural cases')
    parser.add_argument('--baseline-source', type=Path, help='Frozen source tree to use as the before version')
    parser.add_argument('--check-structural-codes', action='store_true', help='Require identical undirected codes and orders across the before and final versions (and digraph codes with --baseline-digraph-api and the digraph-structural mode)')
    parser.add_argument('--baseline-digraph-api', action='store_true', help='The baseline source has ColoredDigraph::analyze_structural: time digraph-structural before and after')
    args = parser.parse_args()
    assert args.repeats >= 5 and args.target_ms > 0
    if args.series and not all(c in 'abcdefghijklmnopqrstuvwxyz0123456789-' for c in args.series):
        parser.error('--series must contain only lowercase ASCII letters, digits and hyphens')
    if (args.compare_module_kernel or args.baseline_source) and not args.series:
        parser.error('a custom source comparison needs a named series')
    if args.baseline_digraph_api and not args.baseline_source:
        parser.error('--baseline-digraph-api needs --baseline-source')
    if args.baseline_digraph_api:
        VERSIONS['digraph-structural'] = ['before', 'final']
    os.environ['CARGO_INCREMENTAL'] = '0'
    roots = dict(ROOTS)
    if args.baseline_source:
        roots['before'] = args.baseline_source.resolve()
    if args.compare_module_kernel:
        roots['sparse'] = sparse_module_reference(args.series)
    builds = {}
    for label, root in roots.items():
        builds[label] = {kind: build(label, root, allocation, args.series, 'digraph-structural' in args.modes,
                                     args.baseline_digraph_api)
                         for kind, allocation in [('timing', False), ('allocation', True)]}
        print('Built', label, flush=True)
    listing = subprocess.check_output([str(builds['final']['timing'][0]), '--list'], encoding='utf-8').split('\n')
    cases = [line.split(',')[:2] for line in listing if line.strip()]
    # No compilation or other heavy work after this point.
    cpu = affinity()
    code_check = None
    if args.compare_module_kernel or args.check_structural_codes:
        labels = ['final']
        if args.compare_module_kernel:
            labels.append('sparse')
        if args.check_structural_codes:
            labels.append('before')
        commands = {label: [str(builds[label]['timing'][0]), '--structural-codes']
                    for label in labels}
        payloads = {label: subprocess.check_output(command) for label, command in commands.items()}
        for label in labels[1:]:
            assert payloads['final'] == payloads[label], (label, 'canonical codes or orders changed')
        import hashlib
        code_check = dict(cases=len(payloads['final'].splitlines()), relabelings_per_case=2,
                          output_sha256=hashlib.sha256(payloads['final']).hexdigest(), commands=commands)
        if args.check_structural_codes and args.baseline_digraph_api and 'digraph-structural' in args.modes:
            # Coloured digraphs: the benchmark cases and random nested
            # substitutions must keep their codes and orders byte for byte.
            digraph_commands = {label: [str(builds[label]['timing'][0]), '--digraph-codes']
                                for label in ('final', 'before')}
            digraph_payloads = {label: subprocess.check_output(command)
                                for label, command in digraph_commands.items()}
            # Lines are `name,n,order,depth fallbacks,code`. Orders must agree
            # everywhere; codes wherever the before tree had no depth
            # fallback (peeling, version 5, changes only those).
            rows = {label: [line.split(b',', 4) for line in payload.splitlines()]
                    for label, payload in digraph_payloads.items()}
            assert [r[:3] for r in rows['final']] == [r[:3] for r in rows['before']], 'digraph orders changed'
            changed = [b[0].decode() for f, b in zip(rows['final'], rows['before']) if f[4] != b[4]]
            unexpected = [b[0].decode() for f, b in zip(rows['final'], rows['before'])
                          if f[4] != b[4] and b[3] == b'0']
            assert not unexpected, ('digraph codes changed without a depth fallback', unexpected)
            code_check['digraph'] = dict(
                codes_changed_after_depth_fallback=changed,
                cases=len(digraph_payloads['final'].splitlines()), relabelings_per_case=2,
                output_sha256=hashlib.sha256(digraph_payloads['final']).hexdigest(),
                commands=digraph_commands)
    rng = random.Random(202611161)
    results = []
    power_before = ac_line_status()
    for family, case in cases:
        if args.filter and args.filter not in family and args.filter not in case:
            continue
        for mode in args.modes:
            if (family == 'group') != (mode == 'op') or (family == 'digraph') != mode.startswith('digraph'):
                continue
            if mode in ('iso', 'noniso') and case not in PAIR_CASES:
                continue
            if mode == 'realize' and case not in REALIZE_CASES:
                continue
            labels = VERSIONS[mode] + (['sparse'] if mode == 'structural' and args.compare_module_kernel else [])
            binaries = {label: builds[label]['timing'][0] for label in labels}
            first = sample(binaries[labels[0]], case, 1, mode)
            if first is None:
                continue  # the mode does not apply (e.g. no non-isomorphic switch exists)
            iterations = {}
            for label in labels:
                probe = sample(binaries[label], case, 3, mode)
                iterations[label] = max(1, min(1_000_000, int(args.target_ms*1e6/max(1, probe['ns_per_op']))))
                sample(binaries[label], case, iterations[label], mode)  # full batch warmup, excluded
            samples = {label: [] for label in labels}
            for trial in range(args.repeats):
                order = list(labels)
                rng.shuffle(order)
                for label in order:
                    result = sample(binaries[label], case, iterations[label], mode)
                    result['trial'] = trial
                    samples[label].append(result)
            allocations = {label: [sample(builds[label]['allocation'][0], case, 1, mode) for _ in range(3)] for label in labels}
            answers = {x['answer'] for values in samples.values() for x in values}
            assert len(answers) == 1, (case, mode, answers)
            summary = {}
            for label, values in samples.items():
                times = [x['ns_per_op'] for x in values]
                assert all(x == allocations[label][0] for x in allocations[label]), (case, mode, label)
                summary[label] = dict(median_ns=statistics.median(times), min_ns=min(times), max_ns=max(times),
                                      nodes=values[0]['nodes'], leaves=values[0]['leaves'],
                                      generic_searches=values[0]['generic_searches'],
                                      largest_generic_search=values[0]['largest_generic_search'],
                                      decomposition_nodes=values[0]['decomposition_nodes'],
                                      phase_ns=dict(recognition=values[0]['recognition_ns'], generic=values[0]['generic_ns'], group=values[0]['group_ns']),
                                      median_peak_private_commit_bytes=statistics.median(x['peak_private_commit_bytes'] for x in values),
                                      median_peak_working_set_bytes=statistics.median(x['peak_working_set_bytes'] for x in values),
                                      allocation_calls=allocations[label][0]['allocation_calls'],
                                      requested_bytes=allocations[label][0]['requested_bytes'])
            entry = dict(family=family, case=case, mode=mode, answer=answers.pop(), vertices=first['vertices'], edges=first['edges'],
                         iterations=iterations, summary=summary, samples=samples)
            if len(labels) > 1:
                entry['speedup'] = {label: summary['before']['median_ns']/summary[label]['median_ns'] for label in labels[1:]}
                entry['paired_ratio_bootstrap_95'] = {label: interval(samples['before'], samples[label], rng) for label in labels[1:]}
            if 'sparse' in labels:
                entry['word_kernel_speedup'] = summary['sparse']['median_ns']/summary['final']['median_ns']
                entry['word_kernel_paired_ratio_bootstrap_95'] = interval(samples['sparse'], samples['final'], rng)
            results.append(entry)
            print(case, mode, {k: round(v['median_ns']) for k, v in summary.items()}, flush=True)
    power_after = ac_line_status()
    # The structural path is also compared with the generic path of the same tree.
    by_key = {(r['case'], r['mode']): r for r in results}
    for (case, mode), entry in by_key.items():
        generic = by_key.get((case, 'digraph-generic' if mode == 'digraph-structural' else 'generic'))
        if mode in ('structural', 'digraph-structural') and generic:
            entry['speedup_vs_final_generic'] = generic['summary']['final']['median_ns']/entry['summary']['final']['median_ns']
            entry['paired_ratio_vs_final_generic_bootstrap_95'] = interval(generic['samples']['final'], entry['samples']['final'], rng)
    report = dict(passed=True, timestamp_utc=datetime.now(timezone.utc).isoformat(), platform=platform.platform(),
                  processor=platform.processor(), logical_cpu=cpu,
                  ac_line_status_before=power_before, ac_line_status_after=power_after,
                  rustc=subprocess.check_output(['rustc', TOOLCHAIN, '-Vv'], encoding='utf-8'),
                  harness_sha256={name: digest(HARNESS/name) for name in HARNESS_FILES},
                  repeats=args.repeats, target_batch_ms=args.target_ms,
                  builds={label: {kind: meta for kind, (_, meta) in variants.items()} for label, variants in builds.items()},
                  measurement_script_sha256=digest(Path(__file__)), measurement_command=['python', '-X', 'utf8', *os.sys.argv],
                  module_kernel_code_check=code_check,
                  results=results, caveats=[
                      'Single machine and session; one pinned logical CPU; fresh process per sample.',
                      'Fixture construction and process start are outside the timed batch; one untimed warmup operation precedes it.',
                      'Paired bootstrap intervals describe variation inside this session, not other machines.',
                      'Structural-versus-generic intervals pair samples of different modes taken minutes apart in the same session.',
                      'chain-* modes time only the BSGS construction from the base, generators and order each tree computed itself.',
                      'Process memory peaks include fixtures, warmup and allocator high water; they are not operation-only usage.',
                      'Allocation counts and requested bytes (including realloc) come from three separate untimed one-operation probes.',
                      'Input vertices are shuffled by a fixed seed. Non-isomorphic partners are the first degree-preserving two-edge switch in a fixed sequence with a distinct structural code.'])
    verify(report)
    suffix = f'-{args.series}' if args.series else ''
    output = ROOT/f'docs/validation/followup-{args.date}{suffix}.json'
    output.write_text(json.dumps(report, indent=2)+'\n', encoding='utf-8')
    with output.with_suffix('.csv').open('w', newline='', encoding='utf-8') as stream:
        writer = csv.writer(stream)
        writer.writerow(['family', 'case', 'mode', 'version', 'vertices', 'edges', 'median_ns', 'min_ns', 'max_ns', 'speedup_vs_before',
                         'ratio_ci_low', 'ratio_ci_high', 'nodes', 'leaves', 'generic_searches', 'largest_generic_search',
                         'recognition_ns', 'generic_ns', 'group_ns', 'peak_private_commit_bytes', 'peak_working_set_bytes',
                         'allocation_calls', 'requested_bytes', 'answer'])
        for item in results:
            for label, s in item['summary'].items():
                if label == 'before':
                    speed, ci = 1.0, ['', '']
                elif 'speedup' not in item:
                    # Single-tree mode: the ratio is against the same tree's generic mode.
                    speed = item.get('speedup_vs_final_generic', '')
                    ci = item.get('paired_ratio_vs_final_generic_bootstrap_95', ['', ''])
                else:
                    speed, ci = item['speedup'][label], item['paired_ratio_bootstrap_95'][label]
                writer.writerow([item['family'], item['case'], item['mode'], label, item['vertices'], item['edges'], s['median_ns'], s['min_ns'], s['max_ns'],
                                 speed, ci[0], ci[1], s['nodes'], s['leaves'], s['generic_searches'], s['largest_generic_search'],
                                 s['phase_ns']['recognition'], s['phase_ns']['generic'], s['phase_ns']['group'],
                                 s['median_peak_private_commit_bytes'], s['median_peak_working_set_bytes'],
                                 s['allocation_calls'], s['requested_bytes'], item['answer'][:60]])
    print('Wrote', output, flush=True)


if __name__ == '__main__':
    main()
