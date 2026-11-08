"""Build/test V5, rerun every GAP suite, and publish a consistent hash bundle.

Run from the workspace root. Requires the GNU Rust toolchain, GAP and Digraphs.
No passed summary is published until all checks and final source/hash checks pass.
"""
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

from gap_common import ROOT


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def sources():
    files=[ROOT/'Cargo.toml',ROOT/'Cargo.lock']
    for directory in ['src','crates','tests','benches']:
        files+=list((ROOT/directory).rglob('*.rs'))
    files+=list((ROOT/'crates').rglob('Cargo.toml'))
    return {p.relative_to(ROOT).as_posix():digest(p) for p in sorted(files)}


def run(command):
    p=subprocess.run(command,cwd=ROOT,capture_output=True,text=True,encoding='utf-8',errors='replace')
    if p.returncode:
        print(p.stdout+p.stderr,flush=True)
        raise SystemExit(p.returncode)
    return p.stdout+p.stderr


def main():
    os.environ['CARGO_INCREMENTAL']='0'
    initial=sources();checks=[]
    commands=[['fmt','--all','--','--check'],['clippy','--workspace','--all-targets','--locked','--offline','--','-D','warnings'],
              ['test','--workspace','--locked','--offline'],['test','--release','--workspace','--locked','--offline'],
              ['build','--release','--workspace','--locked','--offline']]
    for tail in commands:
        command=['cargo','+stable-x86_64-pc-windows-gnu',*tail]
        output=run(command)
        check=dict(command=command,exit_code=0,passed_tests=sum(int(n) for n in re.findall(r'test result: ok\. (\d+) passed',output)))
        checks.append(check);print(json.dumps(check),flush=True)
    binary=ROOT/'target/release/caylex.exe';binary_hash=digest(binary)
    version=run([str(binary),'--version']).strip();print(version,flush=True)
    reports=[]
    for script,label in [('verify_gap','gap'),('verify_refiners_gap','refiners-gap'),('verify_audit2_gap','transitive-gap'),('verify_realization_gap','realization-gap'),('verify_v5_gap','v5-gap')]:
        path=ROOT/f'docs/validation/{label}-audit4-2026-11-08.json'
        command=['python','-X','utf8',str(ROOT/f'scripts/{script}.py'),'--output',str(path)]
        if script=='verify_gap':command+=['--random-cases','128']
        run(command)
        report=json.loads(path.read_text(encoding='utf-8'))
        assert report['passed'] and report['engine_executable_sha256']==binary_hash,path
        reports.append(dict(path=path.relative_to(ROOT).as_posix(),sha256=digest(path)))
        print(label,'passed',flush=True)
    assert sources()==initial,'Sources changed during validation; rerun on the new source.'
    assert digest(binary)==binary_hash,'Executable changed during validation.'
    summary=dict(passed=True,engine_version=5,canonical_code_version=5,version=version,
                 timestamp_utc=datetime.now(timezone.utc).isoformat(),checks=checks,
                 engine_executable_sha256=binary_hash,condense_executable_sha256=digest(ROOT/'target/release/condense.exe'),
                 source_sha256=initial,reports=reports,
                 clippy_scope='Whole workspace/all targets, with explicit existing compatibility style allowances in imported crates.')
    path=ROOT/'docs/validation/checks-audit4-2026-11-08.json'
    path.write_text(json.dumps(summary,indent=2)+'\n',encoding='utf-8')
    print('Validated V5; all GAP reports match',binary_hash,flush=True)


if __name__=='__main__':main()
