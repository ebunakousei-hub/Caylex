"""Compare deterministic construction counters, without timing either engine."""
import argparse
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import subprocess

from gap_common import ROOT, default_caylex


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--before', type=Path, required=True)
    parser.add_argument('--after', type=Path, default=default_caylex())
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    dataset = ROOT / 'datasets/benchmark_groups.json'
    cases = json.loads(dataset.read_text(encoding='utf-8'))
    request = json.dumps([dict(case, verify=True) for case in cases])
    binaries = dict(before=args.before.resolve(), after=args.after.resolve())
    results = {}
    for name, binary in binaries.items():
        result = subprocess.run([str(binary), 'group', '-'], input=request,
                                text=True, encoding='utf-8', capture_output=True, check=True)
        results[name] = json.loads(result.stdout)
        if len(results[name]) != len(cases):
            raise RuntimeError(f'{name}: incomplete response')
    rows = []
    for i, case in enumerate(cases):
        before, after = results['before'][i], results['after'][i]
        if before['order'] != after['order']:
            raise RuntimeError(f'{case["name"]}: group orders differ')
        rows.append(dict(name=case['name'], order=after['order'],
                         before=before['build_stats'], after=after['build_stats']))
    report = dict(passed=True, timestamp_utc=datetime.now(timezone.utc).isoformat(),
                  kind='operation_counters_only', dataset=dataset.relative_to(ROOT).as_posix(),
                  dataset_sha256=digest(dataset),
                  binaries={name: dict(path=str(path), sha256=digest(path))
                            for name, path in binaries.items()}, cases=rows)
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(report, indent=2) + '\n', encoding='utf-8')
    for row in rows:
        print(row['name'], row['before']['schreier_candidates'], '->',
              row['after']['schreier_candidates'], 'commuting skipped:',
              row['after'].get('commuting_relations_skipped', 0))


if __name__ == '__main__':
    main()
