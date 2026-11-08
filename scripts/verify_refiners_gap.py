"""Independent GAP equalities for composable constraints and colored arcs."""
import argparse
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import random
from cases import cycle, symmetric
from gap_common import caylex, default_caylex, find_gap, gap_group, gap_permutation, records, run_gap
from verify_gap import require


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--gap")
    parser.add_argument("--caylex",type=Path,default=default_caylex())
    parser.add_argument("--seed",type=int,default=20261108)
    parser.add_argument("--output",type=Path,required=True)
    args=parser.parse_args()
    rng=random.Random(args.seed)
    cases=[]
    for trial in range(12):
        n=3+trial%4
        generators=symmetric(n) if trial%3==0 else [rng.sample(range(n),n) for _ in range(trial%3)]
        other=[rng.sample(range(n),n) for _ in range(1+trial%2)]
        for operation in ["intersection","centralizer","normalizer","set_stabilizer","tuple_stabilizer","set_transporter","tuple_transporter"]:
            cases.append(dict(degree=n,generators=generators,other_generators=other,operation=operation,
                              points=[0,n-1],left=[0,1],right=[1,n-1] if trial%2 else [1]))
    actual=caylex(args.caylex,"search",cases)
    script=['Print("@@META ",[GAPInfo.Version],"\\n");;']
    for i,(case,result) in enumerate(zip(cases,actual)):
        n=case["degree"]; op=case["operation"]
        script += [f'G:={gap_group(case["generators"])};;',f'H:={gap_group(case["other_generators"])};;']
        points=json.dumps([p+1 for p in case["points"]])
        left=json.dumps([p+1 for p in case["left"]]); right=json.dumps([p+1 for p in case["right"]])
        if op.endswith("transporter"):
            action="OnSets" if op=="set_transporter" else "OnTuples"
            script += [f'left:={left};; right:={right};; R:=RepresentativeAction(G,left,right,{action});;']
            valid="true" if result["permutation"] is None else f'({gap_permutation(result["permutation"])} in G and {action}(left,{gap_permutation(result["permutation"])})=right)'
            script += [f'Print("@@TRANSPORT [{i},",R<>fail,",",{valid},"]\\n");;']
        else:
            expr={"intersection":"Intersection(G,H)","centralizer":"Centralizer(G,H)",
                  "normalizer":f"Intersection(G,Normalizer(SymmetricGroup({n}),H))",
                  "set_stabilizer":f"Stabilizer(G,{points},OnSets)","tuple_stabilizer":f"Stabilizer(G,{points},OnTuples)"}[op]
            script += [f'R:={expr};;',f'Print("@@SEARCH [{i},",Size(R),",",R={gap_group(result["generators"])},"]\\n");;']
    digraphs=[]
    for trial in range(20):
        n=3+trial%4
        digraphs.append(dict(degree=n,colors=[rng.randrange(2) for _ in range(n)],
                             edges=[[a,b,c] for a in range(n) for b in range(n) for c in range(2) if rng.random()<0.16]))
    actual_graphs=caylex(args.caylex,"digraph",digraphs)
    script += ['OnColoredArcSets:=function(arcs,p) return Set(arcs,e->[e[1]^p,e[2]^p,e[3]]); end;;']
    for i,(case,result) in enumerate(zip(digraphs,actual_graphs)):
        edges=[[a+1,b+1,c] for a,b,c in case["edges"]]
        script += [f'R:=Stabilizer(SymmetricGroup({case["degree"]}),Set({json.dumps(edges)}),OnColoredArcSets);;']
        for color in sorted(set(case["colors"])):
            points=[v+1 for v,c in enumerate(case["colors"]) if c==color]
            script += [f'R:=Stabilizer(R,{json.dumps(points)},OnSets);;']
        script += [f'Print("@@DIGRAPH [{i},",Size(R),",",R={gap_group(result["generators"])},"]\\n");;']
    output=run_gap(find_gap(args.gap),"\n".join(script))
    groups=records(output,"@@SEARCH "); transporters=records(output,"@@TRANSPORT "); graphs=records(output,"@@DIGRAPH ")
    require(len(groups)==60 and len(transporters)==24 and len(graphs)==20,"missing GAP records")
    for i,order,equal in groups:
        require(str(order)==actual[i]["order"] and equal,f'{i}: {cases[i]["operation"]}')
    for i,exists,valid in transporters:
        require(exists==(actual[i]["permutation"] is not None) and valid,f'{i}: {cases[i]["operation"]}')
    for i,order,equal in graphs:
        require(str(order)==actual_graphs[i]["automorphism_order"] and equal,f'{i}: colored digraph')
    report=dict(passed=True,timestamp_utc=datetime.now(timezone.utc).isoformat(),seed=args.seed,
                gap_version=records(output,"@@META ")[0][0],subgroup_equalities=len(groups),transporter_cases=len(transporters),
                colored_digraph_equalities=len(graphs),engine_executable_sha256=hashlib.sha256(args.caylex.read_bytes()).hexdigest())
    args.output.parent.mkdir(parents=True,exist_ok=True)
    args.output.write_text(json.dumps(report,indent=2)+"\n",encoding="utf-8")
    print(json.dumps(report,indent=2))


if __name__=="__main__":
    main()
