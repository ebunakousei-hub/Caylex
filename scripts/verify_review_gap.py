"""GAP equalities for mixed rebase/adjoin sequences on block and product actions."""
import argparse
from datetime import datetime,timezone
import hashlib
import json
from pathlib import Path
import random
from gap_common import ROOT,caylex,default_caylex,find_gap,gap_group,gap_permutation,records,run_gap


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--gap')
    parser.add_argument('--caylex',type=Path,default=default_caylex())
    parser.add_argument('--output',type=Path,required=True)
    args=parser.parse_args();rng=random.Random(20261109)
    path=ROOT/'datasets/operation_sequences.json';families=json.loads(path.read_text(encoding='utf-8'));cases=[]
    for family in families:
        generators=list(family['generators'])
        for step in family['steps']:
            generators.append(step['adjoin'])
            queries=[]
            for _ in range(8):
                p=list(range(6));rng.shuffle(p);queries.append(p)
            cases.append(dict(degree=6,generators=generators.copy(),base=step['base'],queries=queries,stabilizer_points=step['base'][:2],verify=True))
    actual=caylex(args.caylex,'group',cases)
    script=['Print("@@META ",[GAPInfo.Version],"\\n");;']
    for i,(case,result) in enumerate(zip(cases,actual)):
        script += [f'G:={gap_group(case["generators"])};;',f'S:={gap_group(result["strong_generators"])};;',
                   'qs:=['+','.join(map(gap_permutation,case['queries']))+'];;',
                   f'Print("@@GROUP [{i},",Size(G),",",G=S,",",List(qs,p->p in G),"]\\n");;']
        for stabilizer in result['stabilizers']:
            script += [f'Print("@@STAB [{i},",Stabilizer(G,{stabilizer["point"]+1})={gap_group(stabilizer["generators"])},"]\\n");;']
    output=run_gap(find_gap(args.gap),'\n'.join(script))
    groups=records(output,'@@GROUP ');stabs=records(output,'@@STAB ')
    assert len(groups)==24 and len(stabs)==48
    for i,order,equal,membership in groups:
        assert equal and actual[i]['order']==str(order) and actual[i]['contains']==membership,i
    assert all(equal for _,equal in stabs)
    report=dict(passed=True,timestamp_utc=datetime.now(timezone.utc).isoformat(),gap_version=records(output,'@@META ')[0][0],
        sequence_families=len(families),group_equalities=len(groups),stabilizer_equalities=len(stabs),membership_queries=192,
        dataset_sha256=hashlib.sha256(path.read_bytes()).hexdigest(),engine_executable_sha256=hashlib.sha256(args.caylex.read_bytes()).hexdigest())
    args.output.parent.mkdir(parents=True,exist_ok=True)
    args.output.write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8')
    print(json.dumps(report,indent=2))


if __name__=='__main__':main()
