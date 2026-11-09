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
    args=parser.parse_args()
    date=args.date
    label=args.label
    if not re.fullmatch(r'[a-z0-9-]+',label):parser.error('invalid label')
    if not re.fullmatch(r'\d{4}-\d{2}-\d{2}',date):parser.error('invalid date')
    os.environ['CARGO_INCREMENTAL']='0'
    initial=sources();checks=[]
    for tail in [['fmt','--all','--','--check'],['clippy','--workspace','--all-targets','--locked','--offline','--','-D','warnings'],
                 ['test','--workspace','--locked','--offline'],['test','--release','--workspace','--locked','--offline'],
                 ['build','--release','--workspace','--locked','--offline']]:
        command=['cargo','+stable-x86_64-pc-windows-gnu',*tail]
        output=run(command)
        item=dict(command=command,exit_code=0,passed_tests=sum(int(n) for n in re.findall(r'test result: ok\. (\d+) passed',output)))
        checks.append(item);print(json.dumps(item),flush=True)
    binary=ROOT/'target/release/caylex.exe';binary_hash=digest(binary)
    version=run([str(binary),'--version']).strip();print(version,flush=True)
    reports=[]
    for script,kind in [('verify_gap','gap'),('verify_refiners_gap','refiners-gap'),('verify_audit2_gap','transitive-gap'),
                         ('verify_realization_gap','realization-gap'),('verify_v5_gap','large-order-gap'),('verify_continuation_gap','continued-gap'),('verify_steps_gap','filters-gap'),('verify_limits','resources')]:
        path=ROOT/f'docs/validation/{kind}-{label}-{date}.json'
        command=['python','-X','utf8',str(ROOT/f'scripts/{script}.py'),'--output',str(path)]
        if script=='verify_gap':command+=['--random-cases','128']
        run(command)
        report=json.loads(path.read_text(encoding='utf-8'))
        assert report['passed'] and report['engine_executable_sha256']==binary_hash,path
        reports.append(dict(path=path.relative_to(ROOT).as_posix(),sha256=digest(path)))
        print(kind,'passed',flush=True)
    assert sources()==initial,'Source changed during validation'
    assert digest(binary)==binary_hash,'Binary changed during validation'
    match=re.search(r'engine (\d+); canonical code (\d+)',version)
    assert match,version
    summary=dict(passed=True,engine_version=int(match[1]),canonical_code_version=int(match[2]),timestamp_utc=datetime.now(timezone.utc).isoformat(),version=version,checks=checks,
                 engine_executable_sha256=binary_hash,source_sha256=initial,reports=reports,
                 condense_executable_sha256=digest(ROOT/'target/release/condense.exe'))
    path=ROOT/f'docs/validation/checks-{label}-{date}.json'
    path.write_text(json.dumps(summary,indent=2)+'\n',encoding='utf-8')
    print('All checks passed; source and reports match',binary_hash,flush=True)


if __name__=='__main__':main()
