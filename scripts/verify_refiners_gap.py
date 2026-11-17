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


def nested_digraph(rng,depth,budget):
    """A coloured digraph built by nested substitution (as in tests/structure.rs):
    small random leaves, joined completely by a symmetric label, ordered
    linearly by an asymmetric one, or substituted into a directed cycle or
    the Paley tournament on 7 vertices."""
    if depth==0 or budget<4 or rng.randrange(4)==0:
        n=1+rng.randrange(3)
        edges=[[a,b,rng.randrange(2)] for a in range(n) for b in range(n) if a!=b and rng.randrange(3)==0]
        edges+=[[a,a,8] for a in range(n) if rng.randrange(6)==0]
        return n,edges,[rng.randrange(2) for _ in range(n)]
    kind=rng.randrange(3)
    k=(7 if rng.randrange(2)==0 else 3+rng.randrange(3)) if kind==2 else 2+rng.randrange(3)
    children=[]
    for i in range(k):
        children.append(children[rng.randrange(i)] if i>0 and rng.randrange(2)==0 else nested_digraph(rng,depth-1,budget//k))
    start=[0]
    for n,_,_ in children:
        start.append(start[-1]+n)
    edges=[[a+start[i],b+start[i],c] for i,(_,inner,_) in enumerate(children) for a,b,c in inner]
    colors=[c for _,_,cs in children for c in cs]
    def join(i,j,forward,backward):
        for x in range(start[i],start[i+1]):
            for y in range(start[j],start[j+1]):
                edges.extend([x,y,c] for c in forward)
                edges.extend([y,x,c] for c in backward)
    if kind==0:
        label=[3] if rng.randrange(2)==0 else [3,4]
        for i in range(k):
            for j in range(i+1,k):
                join(i,j,label,label)
    elif kind==1:
        forward,backward=[([5],[]),([5],[6]),([5,6],[6])][rng.randrange(3)]
        for i in range(k):
            for j in range(i+1,k):
                join(i,j,forward,backward)
    else:
        for i in range(k):
            for d in ([1,2,4] if k==7 else [1]):
                join(i,(i+d)%k,[7],[])
    return start[-1],edges,colors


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
    script=['if LoadPackage("digraphs")=fail then Error("Digraphs required"); fi;;','Print("@@META ",[GAPInfo.Version],"\\n");;']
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
    # Structural analysis of coloured digraphs (0.6.6): the random digraphs
    # above, and unions of copies and blow-ups whose classes are twins.
    structured=[]
    for trial in range(20):
        k=2+trial%3
        quotient=[[a,b,rng.randrange(2)] for a in range(k) for b in range(k) if a!=b and rng.random()<0.45]
        sizes=[1+rng.randrange(3) for _ in range(k)]
        inside=[rng.choice([None,0,1]) for _ in range(k)]
        start=[sum(sizes[:v]) for v in range(k+1)]
        edges=[[x,y,c] for a,b,c in quotient for x in range(start[a],start[a+1]) for y in range(start[b],start[b+1])]
        edges+=[[x,y,inside[v]] for v in range(k) if inside[v] is not None for x in range(start[v],start[v+1]) for y in range(start[v],start[v+1]) if x!=y]
        n=start[k]
        copies=1+trial%2
        edges=[[a+copy*n,b+copy*n,c] for copy in range(copies) for a,b,c in edges]
        structured.append(dict(degree=n*copies,colors=[int(trial%4==0 and v%3==0) for v in range(n*copies)],edges=edges))
    # Maximal strong modules of coloured digraphs (complete, linear and
    # prime roots, nested), each also relabelled at random.
    nested=[]
    while len(nested)<40:
        n,edges,colors=nested_digraph(rng,3,40)
        if n<4:
            continue
        edges=sorted({tuple(e) for e in edges})
        p=rng.sample(range(n),n)
        moved_colors=[0]*n
        for v,c in enumerate(colors):
            moved_colors[p[v]]=c
        nested.append(dict(degree=n,colors=colors,edges=[list(e) for e in edges]))
        nested.append(dict(degree=n,colors=moved_colors,edges=sorted([p[a],p[b],c] for a,b,c in edges)))
    # Chains of universal vertices (peeled in version 5): a small core (a
    # directed cycle, two triangles, or nothing), then vertices joined to
    # everything before by one label (none, symmetric, one way, or both
    # ways in a pair), each also relabelled at random.
    chains=[]
    while len(chains)<40:
        core=rng.choice([0,3,4,5,6])
        n=core;edges=[];colors=[0]*core
        if core==6:
            edges+=[[base+v,base+(v+1)%3,4] for base in (0,3) for v in range(3)]
        else:
            edges+=[[v,(v+1)%core,4] for v in range(core)]
        for _ in range(rng.randrange(4,16)):
            kind=rng.randrange(5);color=rng.randrange(2)
            for how in ([2,3] if kind==4 else [kind]*rng.choice([1,1,2])):
                v=n;n+=1;colors.append(int(rng.randrange(4)==0))
                for w in range(v):
                    if how==1: edges+=[[v,w,color],[w,v,color]]
                    elif how==2: edges.append([v,w,color+2])
                    elif how==3: edges.append([w,v,color+2])
        if n<4 or n>60:
            continue
        edges=sorted({tuple(e) for e in edges})
        p=rng.sample(range(n),n)
        moved_colors=[0]*n
        for v,c in enumerate(colors):
            moved_colors[p[v]]=c
        chains.append(dict(degree=n,colors=colors,edges=[list(e) for e in edges]))
        chains.append(dict(degree=n,colors=moved_colors,edges=sorted([p[a],p[b],c] for a,b,c in edges)))
    structural_inputs=[dict(case,directed=True) for case in digraphs+structured+nested+chains]
    actual_structural=caylex(args.caylex,"structure",structural_inputs)
    script += ['OnColoredArcSets:=function(arcs,p) return Set(arcs,e->[e[1]^p,e[2]^p,e[3]]); end;;']
    # Independent of the orbit-based stabilizer below (too slow beyond n ~ 8):
    # subdivide every coloured arc a -> b by a midpoint coloured by the arc
    # colour, take Digraphs' AutomorphismGroup of the coloured gadget, and
    # restrict it to the original vertices. Midpoints and originals carry
    # disjoint colours, and a midpoint determines its arc, so the restriction
    # is exactly the group of colour-preserving automorphisms.
    for i,(case,result) in enumerate(zip(structural_inputs,actual_structural)):
        n=case["degree"]
        vertex_palette={c:k+1 for k,c in enumerate(sorted(set(case["colors"])))}
        arc_palette={c:len(vertex_palette)+k+1 for k,c in enumerate(sorted({c for _,_,c in case["edges"]}))}
        neighbors=[[] for _ in range(n)]
        colors=[vertex_palette[c] for c in case["colors"]]
        for a,b,c in case["edges"]:
            neighbors[a].append(len(neighbors)+1)
            neighbors.append([b+1])
            colors.append(arc_palette[c])
        script += [f'D:=Digraph({json.dumps(neighbors)});;A:=AutomorphismGroup(D,{json.dumps(colors)});;R:=Action(A,[1..{n}]);;',
                   f'Print("@@SDIGRAPH [{i},",Size(R),",",R={gap_group(result["generators"])},"]\\n");;']
    for i,(case,result) in enumerate(zip(digraphs,actual_graphs)):
        edges=[[a+1,b+1,c] for a,b,c in case["edges"]]
        script += [f'R:=Stabilizer(SymmetricGroup({case["degree"]}),Set({json.dumps(edges)}),OnColoredArcSets);;']
        for color in sorted(set(case["colors"])):
            points=[v+1 for v,c in enumerate(case["colors"]) if c==color]
            script += [f'R:=Stabilizer(R,{json.dumps(points)},OnSets);;']
        script += [f'Print("@@DIGRAPH [{i},",Size(R),",",R={gap_group(result["generators"])},"]\\n");;']
    output=run_gap(find_gap(args.gap),"\n".join(script))
    groups=records(output,"@@SEARCH "); transporters=records(output,"@@TRANSPORT "); graphs=records(output,"@@DIGRAPH ")
    structural_graphs=records(output,"@@SDIGRAPH ")
    require(len(groups)==60 and len(transporters)==24 and len(graphs)==20 and len(structural_graphs)==120,"missing GAP records")
    for i,order,equal in groups:
        require(str(order)==actual[i]["order"] and equal,f'{i}: {cases[i]["operation"]}')
    for i,exists,valid in transporters:
        require(exists==(actual[i]["permutation"] is not None) and valid,f'{i}: {cases[i]["operation"]}')
    for i,order,equal in graphs:
        require(str(order)==actual_graphs[i]["automorphism_order"] and equal,f'{i}: colored digraph')
    for i,order,equal in structural_graphs:
        result=actual_structural[i]
        require(str(order)==result["automorphism_order"] and equal and result["canonical_code_kind"]=="structural",f'{i}: structural colored digraph')
    first=len(digraphs)+len(structured)
    for i in range(first,len(structural_inputs),2):
        require(actual_structural[i]["canonical_code"]==actual_structural[i+1]["canonical_code"],f'{i}: relabelled structural code')
    module_totals={key:sum(r["structure"][key] for r in actual_structural[first:first+len(nested)]) for key in ("module_nodes","linear_nodes","join_nodes")}
    require(all(v>0 for v in module_totals.values()),f'module rules not exercised: {module_totals}')
    chain_totals={key:sum(r["structure"][key] for r in actual_structural[first+len(nested):]) for key in ("peeled_nodes","union_nodes","join_nodes","linear_nodes","twin_nodes")}
    require(all(v>0 for v in chain_totals.values()),f'peeling not exercised: {chain_totals}')
    report=dict(passed=True,timestamp_utc=datetime.now(timezone.utc).isoformat(),seed=args.seed,
                gap_version=records(output,"@@META ")[0][0],subgroup_equalities=len(groups),transporter_cases=len(transporters),
                colored_digraph_equalities=len(graphs),structural_colored_digraph_equalities=len(structural_graphs),
                structural_digraphs_decomposed=sum(r["structure"]["decomposed"] for r in actual_structural),
                nested_module_digraphs=len(nested),nested_module_totals=module_totals,
                chain_digraphs=len(chains),chain_totals=chain_totals,engine_executable_sha256=hashlib.sha256(args.caylex.read_bytes()).hexdigest())
    args.output.parent.mkdir(parents=True,exist_ok=True)
    args.output.write_text(json.dumps(report,indent=2)+"\n",encoding="utf-8")
    print(json.dumps(report,indent=2))


if __name__=="__main__":
    main()
