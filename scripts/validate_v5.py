"""Historical entry point: validate the current engine, tests and every GAP suite.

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
    for directory in ['src','crates','tests','benches','examples']:
        files+=list((ROOT/directory).rglob('*.rs'))
    files+=list((ROOT/'crates').rglob('Cargo.toml'))
    files+=list((ROOT/'scripts').glob('*.py'))
    for harness in ['comparison','optimization','structure','sgs','followup']:
        files += [ROOT/'benchmarks'/harness/name for name in ['Cargo.toml','Cargo.lock','main.rs','allocations.rs'] if (ROOT/'benchmarks'/harness/name).exists()]
    files+=list((ROOT/'datasets').glob('*.json'))
    files+=list((ROOT/'licenses').glob('*.json'))
    files += [ROOT/'LICENSE', ROOT/'NOTICE', ROOT/'crates/drlib/LICENSE', ROOT/'crates/condense/LICENSE']
    for name in ['.cargo/config.toml','rust-toolchain.toml']:
        if (ROOT/name).exists():files.append(ROOT/name)
    return {p.relative_to(ROOT).as_posix():digest(p) for p in sorted(files)}


def run(command):
    p=subprocess.run(command,cwd=ROOT,capture_output=True,text=True,encoding='utf-8',errors='replace')
    if p.returncode:
        print(p.stdout+p.stderr,flush=True)
        raise SystemExit(p.returncode)
    return p.stdout+p.stderr


def main():
    from validate_workspace import main as validate_current
    validate_current()


if __name__=='__main__':main()
