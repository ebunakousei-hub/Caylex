"""Focused GAP regression for the audit's transitive group failure cases."""
import argparse
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
from cases import cycle,symmetric,compose,inverse
from gap_common import ROOT,caylex,default_caylex,find_gap,gap_group,records,run_gap
from verify_gap import require


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--gap")
    parser.add_argument("--caylex",type=Path,default=default_caylex())
    parser.add_argument("--output",type=Path,required=True)
    args=parser.parse_args()
    intersection=json.loads((ROOT/"datasets/audit2-transitive-intersection.json").read_text())
    cases=[intersection,dict(degree=14,generators=symmetric(14),other_generators=[cycle(14)],operation="normalizer",node_limit=3000)]
    for n in [5,7,9,12]:
        c=cycle(n);q=list(reversed(range(n)))
        # Includes non-prime cyclic orders and conjugate/identical actions.
        h=compose(compose(inverse(q),c),q)
        cases += [dict(degree=n,generators=[c],other_generators=[h],operation="intersection",node_limit=2000),
                  dict(degree=n,generators=symmetric(n),other_generators=[c],operation="normalizer",node_limit=10000)]
    actual=caylex(args.caylex,"search",cases)
    script=['Print("@@META ",[GAPInfo.Version],"\\n");;']
    for i,(case,result) in enumerate(zip(cases,actual)):
        script += [f'G:={gap_group(case["generators"])};; H:={gap_group(case["other_generators"])};;']
        expression='Intersection(G,H)' if case['operation']=='intersection' else f'Intersection(G,Normalizer(SymmetricGroup({case["degree"]}),H))'
        script += [f'R:={expression};;',f'Print("@@AUDIT [{i},",Size(R),",",R={gap_group(result["generators"])},"]\\n");;']
    output=run_gap(find_gap(args.gap),"\n".join(script))
    checked=records(output,"@@AUDIT ");require(len(checked)==len(cases),"missing GAP audit records")
    for i,order,equal in checked:
        require(equal and str(order)==actual[i]['order'],f'audit case {i}')
    report=dict(passed=True,timestamp_utc=datetime.now(timezone.utc).isoformat(),gap_version=records(output,"@@META ")[0][0],
                group_equalities=len(checked),engine_executable_sha256=hashlib.sha256(args.caylex.read_bytes()).hexdigest(),
                cases=[dict(degree=c['degree'],operation=c['operation'],order=r['order'],stats=r['stats']) for c,r in zip(cases,actual)])
    args.output.parent.mkdir(parents=True,exist_ok=True)
    args.output.write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8')
    print(json.dumps(report,indent=2))


if __name__=='__main__':
    main()
