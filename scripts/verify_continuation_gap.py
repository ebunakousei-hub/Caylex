"""GAP certificates for relative canonicalization and JSON input-generator SLPs."""
import argparse
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
from cases import cycle,compose,inverse
from gap_common import caylex,default_caylex,find_gap,gap_group,gap_permutation,records,run_gap
from verify_gap import require


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--gap')
    parser.add_argument('--caylex',type=Path,default=default_caylex())
    parser.add_argument('--output',type=Path,required=True)
    args=parser.parse_args()
    q=[2,4,1,0,3]
    conjugate=lambda p:compose(compose(inverse(q),p),q)
    groups=[[conjugate(cycle(5)),conjugate([0,4,3,2,1])],
            [conjugate(cycle(5)),conjugate(cycle(5,[0,1,2]))],
            [conjugate(cycle(5,[0,1,2])),conjugate(cycle(5,[0,1])),conjugate(cycle(5,[3,4]))]]
    pairs=[(a,b) for b in range(1,5) for a in range(b)]
    cases=[]
    for generators in groups:
        for mask in [0,1,7,19,73,155,341,511,682,1023]:
            edges=[e for i,e in enumerate(pairs) if mask>>i&1]
            moved=[(q[a],q[b]) for a,b in edges]
            # q need not belong to this subgroup, so only certify the original
            # case; orbit covariance is tested exhaustively by Rust closure.
            cases.append(dict(degree=5,generators=generators,object=dict(kind='graph',edges=edges)))
    actual=caylex(args.caylex,'canonical',cases)
    script=['LoadPackage("digraphs");;','Print("@@META ",[GAPInfo.Version],"\\n");;']
    for i,(case,result) in enumerate(zip(cases,actual)):
        edges={tuple(sorted(e)) for e in case['object']['edges']}
        rows=[[b+1 for b in range(5) if tuple(sorted((a,b))) in edges] for a in range(5)]
        script += [f'G:={gap_group(case["generators"])};;',f'A:=AutomorphismGroup(Digraph({rows}));; H:=Intersection(G,A);;',
                   f'Print("@@REL [{i},",Size(H),",",H={gap_group(result["stabilizer_generators"])},",",{gap_permutation(result["canonical_label"])} in G,"]\\n");;']
    checked_slps=0
    inputs=[list(range(5)),cycle(5),cycle(5,[0,1]),cycle(5)]
    queries=[cycle(5,[0,2]),compose(cycle(5),cycle(5,[1,4])),list(range(5))]
    answers=caylex(args.caylex,'factorize',[dict(degree=5,generators=inputs,permutation=p) for p in queries])
    for i,(query,answer) in enumerate(zip(queries,answers)):
        require(answer['member'],'expected S5 member')
        slp=answer['input_slp'];require(slp['input_count']==len(inputs),'input indices')
        script += [f'gens:=GeneratorsOfGroup({gap_group(inputs)});;']
        # Preserve duplicate and identity positions instead of using GAP's
        # potentially simplified generating list.
        script += ['gens:=['+','.join(gap_permutation(p) for p in inputs)+'];;','steps:=[];;']
        for instruction in slp['instructions']:
            op=instruction['op']
            if op=='identity':expression='()'
            elif op=='input':expression=f'gens[{instruction["index"]+1}]'
            elif op=='inverse':expression=f'steps[{instruction["value"]+1}]^-1'
            elif op=='compose':expression=f'steps[{instruction["left"]+1}]*steps[{instruction["right"]+1}]'
            else:raise ValueError(op)
            script += [f'Add(steps,{expression});;']
        script += [f'Print("@@SLP [{i},",steps[{slp["output"]+1}]={gap_permutation(query)},"]\\n");;']
        checked_slps+=1
    output=run_gap(find_gap(args.gap),'\n'.join(script))
    records_relative=records(output,'@@REL ');require(len(records_relative)==len(cases),'relative count')
    for i,order,equal,member in records_relative:
        require(equal and member and actual[i]['stabilizer_order']==str(order),f'relative {i}')
    slps=records(output,'@@SLP ');require(len(slps)==checked_slps and all(equal for _,equal in slps),'SLP evaluation')
    report=dict(passed=True,timestamp_utc=datetime.now(timezone.utc).isoformat(),gap_version=records(output,'@@META ')[0][0],
                relative_stabilizer_equalities=len(cases),input_slp_evaluations=checked_slps,
                engine_executable_sha256=hashlib.sha256(args.caylex.read_bytes()).hexdigest())
    args.output.parent.mkdir(parents=True,exist_ok=True)
    args.output.write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8')
    print(json.dumps(report,indent=2))


if __name__=='__main__':main()
