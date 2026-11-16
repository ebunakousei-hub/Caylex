"""Validate current source and publish one source/binary/GAP provenance bundle."""
import argparse
from datetime import datetime,timezone
import json
import os
from pathlib import Path
import re
from validate_v5 import sources,digest,run
from gap_common import ROOT


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--date',default=datetime.now().date().isoformat(),help='Report date, YYYY-MM-DD')
    parser.add_argument('--label',default='steps',help='Report series name; old reports are preserved')
    parser.add_argument('--benchmark-report',type=Path,help='Verify and bind an existing identical-harness benchmark to current source')
    parser.add_argument('--optimization-report',type=Path,help='Verify and bind the isolated before/after optimization benchmark')
    parser.add_argument('--resource-guard-report',type=Path,help='Bind the inactive resource-check performance guard')
    parser.add_argument('--structure-report',type=Path,help='Bind the before/after structure and order-certificate benchmark')
    parser.add_argument('--sgs-report',type=Path,help='Bind the before/after direct-chain and peeling benchmark')
    parser.add_argument('--followup-report',type=Path,help='Bind the before/after follow-up benchmark (0.6.6)')
    args=parser.parse_args()
    date=args.date
    label=args.label
    if not re.fullmatch(r'[a-z0-9-]+',label):parser.error('invalid label')
    if not re.fullmatch(r'\d{4}-\d{2}-\d{2}',date):parser.error('invalid date')
    os.environ['CARGO_INCREMENTAL']='0'
    initial=sources();checks=[]
    for tail in [['fmt','--all','--','--check'],['clippy','--workspace','--all-targets','--locked','--offline','--','-D','warnings'],
                 ['test','--workspace','--locked','--offline'],['test','--release','--workspace','--locked','--offline'],
                 ['test','--release','-p','caylex','--features','audit-certificates','--test','structure','--test','refiners','--test','extra_vertices','--locked','--offline'],
                 ['build','--release','--workspace','--locked','--offline'],
                 ['build','--release','--example','audit_structural','--locked','--offline'],
                 ['build','--release','--example','audit_structure','--locked','--offline'],
                 ['build','--release','--example','orbital_algebra','--locked','--offline'],
                 ['fmt','--manifest-path','benchmarks/comparison/Cargo.toml','--','--check'],
                 ['clippy','--manifest-path','benchmarks/comparison/Cargo.toml','--all-targets','--locked','--offline','--','-D','warnings'],
                 ['fmt','--manifest-path','benchmarks/optimization/Cargo.toml','--','--check'],
                 ['clippy','--manifest-path','benchmarks/optimization/Cargo.toml','--all-targets','--locked','--offline','--','-D','warnings'],
                 ['clippy','--manifest-path','benchmarks/optimization/Cargo.toml','--all-targets','--all-features','--locked','--offline','--','-D','warnings'],
                 ['fmt','--manifest-path','benchmarks/structure/Cargo.toml','--','--check'],
                 ['clippy','--manifest-path','benchmarks/structure/Cargo.toml','--all-targets','--locked','--offline','--','-D','warnings'],
                 ['clippy','--manifest-path','benchmarks/structure/Cargo.toml','--all-targets','--all-features','--locked','--offline','--','-D','warnings'],
                 ['fmt','--manifest-path','benchmarks/sgs/Cargo.toml','--','--check'],
                 ['clippy','--manifest-path','benchmarks/sgs/Cargo.toml','--all-targets','--locked','--offline','--','-D','warnings'],
                 ['clippy','--manifest-path','benchmarks/sgs/Cargo.toml','--all-targets','--all-features','--locked','--offline','--','-D','warnings'],
                 ['fmt','--manifest-path','benchmarks/followup/Cargo.toml','--','--check'],
                 ['clippy','--manifest-path','benchmarks/followup/Cargo.toml','--all-targets','--locked','--offline','--','-D','warnings'],
                 ['clippy','--manifest-path','benchmarks/followup/Cargo.toml','--all-targets','--all-features','--locked','--offline','--','-D','warnings']]:
        command=['cargo','+stable-x86_64-pc-windows-gnu',*tail]
        output=run(command)
        item=dict(command=command,exit_code=0,passed_tests=sum(int(n) for n in re.findall(r'test result: ok\. (\d+) passed',output)))
        checks.append(item);print(json.dumps(item),flush=True)
    binary=ROOT/'target/release/caylex.exe';binary_hash=digest(binary)
    structural_probe=ROOT/'target/release/examples/audit_structural.exe';structural_probe_hash=digest(structural_probe)
    structure_probe=ROOT/'target/release/examples/audit_structure.exe';structure_probe_hash=digest(structure_probe)
    version=run([str(binary),'--version']).strip();print(version,flush=True)
    reports=[]
    for script,kind in [('verify_gap','gap'),('verify_refiners_gap','refiners-gap'),('verify_audit2_gap','transitive-gap'),
                         ('verify_realization_gap','realization-gap'),('verify_v5_gap','large-order-gap'),('verify_continuation_gap','continued-gap'),('verify_steps_gap','filters-gap'),('verify_review_gap','operations-gap'),('verify_structural_gap','structural-gap'),('verify_structure_gap','structure-gap'),('verify_extra_vertices_gap','extra-vertices-gap'),('verify_limits','resources')]:
        path=ROOT/f'docs/validation/{kind}-{label}-{date}.json'
        command=['python','-X','utf8',str(ROOT/f'scripts/{script}.py'),'--output',str(path)]
        if script=='verify_gap':command+=['--random-cases','128']
        run(command)
        report=json.loads(path.read_text(encoding='utf-8'))
        assert report['passed'] and report['engine_executable_sha256']==binary_hash,path
        if script=='verify_structural_gap':
            assert report['example_executable_sha256']==structural_probe_hash,'structural probe binary changed'
        if script=='verify_structure_gap':
            assert report['example_executable_sha256']==structure_probe_hash,'structure probe binary changed'
        reports.append(dict(path=path.relative_to(ROOT).as_posix(),sha256=digest(path)))
        print(kind,'passed',flush=True)
    benchmarks=[]
    if args.benchmark_report:
        from benchmark_review import tree,HARNESS,DATASET
        path=args.benchmark_report.resolve();report=json.loads(path.read_text(encoding='utf-8'))
        assert report['passed'] and report['builds']['review']['source_sha256']==tree(ROOT),'benchmark source mismatch'
        assert report['harness_sha256']==digest(HARNESS) and report['dataset_sha256']==digest(DATASET)
        for build in report['builds'].values():
            assert tree(Path(build['root']))==build['source_sha256']
            runner=Path(build['command'][-1]).parent
            assert digest(runner/'Cargo.toml')==build['runner_manifest_sha256']
            assert digest(runner/'Cargo.lock')==build['runner_lock_sha256']
            assert digest(runner/'target/release/caylex-comparison.exe')==build['binary_sha256']
        benchmarks.append(dict(path=path.relative_to(ROOT).as_posix(),sha256=digest(path)))
    if args.resource_guard_report:
        from benchmark_optimization import verify,tree
        path=args.resource_guard_report.resolve();report=json.loads(path.read_text(encoding='utf-8'))
        verify(report)
        assert report['builds']['after']['timing']['source_sha256']==tree(ROOT),'resource guard source mismatch'
        assert report['measurement_script_sha256']==digest(ROOT/'scripts/benchmark_resource_guard.py')
        benchmarks.append(dict(path=path.relative_to(ROOT).as_posix(),sha256=digest(path)))
    if args.structure_report:
        from benchmark_structure import verify as verify_structure
        from benchmark_review import tree as source_tree
        path=args.structure_report.resolve();report=json.loads(path.read_text(encoding='utf-8'))
        verify_structure(report)
        assert report['builds']['final']['timing']['source_sha256']==source_tree(ROOT),'structure benchmark source mismatch'
        assert report['measurement_script_sha256']==digest(ROOT/'scripts/benchmark_structure.py')
        benchmarks.append(dict(path=path.relative_to(ROOT).as_posix(),sha256=digest(path)))
    if args.sgs_report:
        from benchmark_sgs import verify as verify_sgs
        from benchmark_review import tree as source_tree
        path=args.sgs_report.resolve();report=json.loads(path.read_text(encoding='utf-8'))
        verify_sgs(report)
        assert report['builds']['final']['timing']['source_sha256']==source_tree(ROOT),'sgs benchmark source mismatch'
        assert report['measurement_script_sha256']==digest(ROOT/'scripts/benchmark_sgs.py')
        benchmarks.append(dict(path=path.relative_to(ROOT).as_posix(),sha256=digest(path)))
    if args.followup_report:
        from benchmark_followup import verify as verify_followup
        from benchmark_review import tree as source_tree
        path=args.followup_report.resolve();report=json.loads(path.read_text(encoding='utf-8'))
        verify_followup(report)
        assert report['builds']['final']['timing']['source_sha256']==source_tree(ROOT),'followup benchmark source mismatch'
        assert report['measurement_script_sha256']==digest(ROOT/'scripts/benchmark_followup.py')
        benchmarks.append(dict(path=path.relative_to(ROOT).as_posix(),sha256=digest(path)))
    if args.optimization_report:
        from benchmark_optimization import verify,tree
        path=args.optimization_report.resolve();report=json.loads(path.read_text(encoding='utf-8'))
        verify(report)
        assert report['stage']=='final'
        from benchmark_optimization import HARNESS
        assert report['harness_sha256']=={name:digest(HARNESS/name) for name in report['harness_sha256']},'current optimization harness mismatch'
        assert report['builds']['final']['timing']['source_sha256']==tree(ROOT),'optimization source mismatch'
        benchmarks.append(dict(path=path.relative_to(ROOT).as_posix(),sha256=digest(path)))
    assert sources()==initial,'Source changed during validation'
    assert digest(binary)==binary_hash,'Binary changed during validation'
    assert digest(structural_probe)==structural_probe_hash,'Structural probe binary changed during validation'
    assert digest(structure_probe)==structure_probe_hash,'Structure probe binary changed during validation'
    match=re.search(r'engine (\d+); canonical code (\d+)',version)
    assert match,version
    summary=dict(passed=True,engine_version=int(match[1]),canonical_code_version=int(match[2]),timestamp_utc=datetime.now(timezone.utc).isoformat(),version=version,checks=checks,
                 engine_executable_sha256=binary_hash,source_sha256=initial,reports=reports,benchmarks=benchmarks,
                 structural_probe_executable_sha256=structural_probe_hash,
                 structure_probe_executable_sha256=structure_probe_hash,
                 condense_executable_sha256=digest(ROOT/'target/release/condense.exe'))
    path=ROOT/f'docs/validation/checks-{label}-{date}.json'
    path.write_text(json.dumps(summary,indent=2)+'\n',encoding='utf-8')
    print('All checks passed; source and reports match',binary_hash,flush=True)


if __name__=='__main__':main()
