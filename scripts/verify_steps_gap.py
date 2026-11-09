"""Independent GAP checks of dense filtered inputs and their input SLPs."""
import argparse
from datetime import datetime, timezone
import hashlib
import itertools
import json
from pathlib import Path
from gap_common import caylex, default_caylex, find_gap, gap_group, gap_permutation, records, run_gap
from verify_gap import require


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--gap')
    parser.add_argument('--caylex', type=Path, default=default_caylex())
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    cases = []
    for n in range(7):
        inputs = list(map(list, itertools.permutations(range(n))))
        inputs.append(list(range(n)))
        cases.append(dict(degree=n, generators=inputs, base=list(reversed(range(n))),
                          stabilizer_points=list(range(n)), verify=True))
    groups = caylex(args.caylex, 'group', cases)
    queries = [dict(degree=c['degree'], generators=c['generators'],
                    permutation=list(reversed(range(c['degree'])))) for c in cases]
    slps = caylex(args.caylex, 'factorize', queries)
    script = ['Print("@@META ",[GAPInfo.Version],"\\n");;']
    for i, (case, group, answer) in enumerate(zip(cases, groups, slps)):
        if case['degree'] >= 3:
            require(group['build_stats']['jerrum_filters'] > 0, f'filter not used: {i}')
        require(answer['member'], f'missing symmetric member: {i}')
        script += [f'G:={gap_group(case["generators"])};;',
                   f'S:={gap_group(group["strong_generators"])};;',
                   f'Print("@@FILTER [{i},",Size(G),",",G=S,"]\\n");;']
        for stabilizer in group['stabilizers']:
            point = stabilizer['point'] + 1
            subgroup = gap_group(stabilizer['generators'])
            script += [f'Print("@@STAB [{i},{point},",Stabilizer(G,{point})={subgroup},"]\\n");;']
        script += ['inputs:=[' + ','.join(map(gap_permutation, case['generators'])) + '];;', 'steps:=[];;']
        slp = answer['input_slp']
        require(slp['input_count'] == len(case['generators']), f'input positions: {i}')
        for instruction in slp['instructions']:
            op = instruction['op']
            if op == 'identity': expression = '()'
            elif op == 'input': expression = f'inputs[{instruction["index"]+1}]'
            elif op == 'inverse': expression = f'steps[{instruction["value"]+1}]^-1'
            elif op == 'compose': expression = f'steps[{instruction["left"]+1}]*steps[{instruction["right"]+1}]'
            else: raise ValueError(op)
            script += [f'Add(steps,{expression});;']
        script += [f'Print("@@SLP [{i},",steps[{slp["output"]+1}]={gap_permutation(queries[i]["permutation"])},"]\\n");;']
    output = run_gap(find_gap(args.gap), '\n'.join(script))
    checked = records(output, '@@FILTER ')
    require(len(checked) == len(cases), 'filter count')
    for i, order, equal in checked:
        require(equal and groups[i]['order'] == str(order), f'filtered group {i}')
    stabs = records(output, '@@STAB ')
    require(len(stabs) == 21 and all(equal for _, _, equal in stabs), 'stabilizers')
    evaluations = records(output, '@@SLP ')
    require(len(evaluations) == len(cases) and all(equal for _, equal in evaluations), 'SLPs')
    report = dict(passed=True, timestamp_utc=datetime.now(timezone.utc).isoformat(),
                  gap_version=records(output, '@@META ')[0][0], filtered_group_equalities=len(checked),
                  stabilizer_equalities=len(stabs), input_slp_evaluations=len(evaluations),
                  largest_input_count=len(cases[-1]['generators']),
                  engine_executable_sha256=hashlib.sha256(args.caylex.read_bytes()).hexdigest())
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(report, indent=2)+'\n', encoding='utf-8')
    print(json.dumps(report, indent=2))


if __name__ == '__main__': main()
