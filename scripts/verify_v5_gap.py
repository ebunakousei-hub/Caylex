"""Focused GAP certificates for V5 exact orders, realization and loop refinement."""
import argparse
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
from gap_common import caylex, default_caylex, find_gap, gap_group, records, run_gap
from verify_gap import require
from verify_realization_gap import graph6


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--gap')
    parser.add_argument('--caylex',type=Path,default=default_caylex())
    parser.add_argument('--output',type=Path,required=True)
    args=parser.parse_args()
    complete=lambda n: graph6(n,{(a,b) for b in range(1,n) for a in range(b)})
    realization=caylex(args.caylex,'realize',dict(probe_graph6=complete(7),host_graph6=complete(35)))
    mixed=[1,0,3,4,2,5]
    central=caylex(args.caylex,'search',dict(degree=6,generators=[[1,2,3,4,5,0],[1,0,2,3,4,5]],other_generators=[mixed],operation='centralizer',depth_limit=2))
    loop=caylex(args.caylex,'digraph',dict(degree=4,colors=[0]*4,edges=[[0,0,7],[1,2,7],[2,3,7],[3,1,7]]))
    script=['LoadPackage("digraphs");;', 'Print("@@META ",[GAPInfo.Version],"\\n");;',
            'G:=SymmetricGroup(35);; S:=Stabilizer(G,[1..7],OnSets);;',
            f'H:={gap_group(realization["subgroup_generators"])};;',
            'Print("@@V5 [",Size(G),",",Binomial(35,7),",",Size(G)=Binomial(35,7)*Size(S),",",H=SymmetricGroup(7),"]\\n");;',
            f'C:=Centralizer(SymmetricGroup(6),{gap_group([mixed])});;',
            f'Print("@@CENT [",Size(C),",",C={gap_group(central["generators"])},"]\\n");;',
            'A:=AutomorphismGroup(Digraph([[1],[3],[4],[2]]));;',
            f'Print("@@LOOP [",Size(A),",",A={gap_group(loop["generators"])},"]\\n");;']
    output=run_gap(find_gap(args.gap),'\n'.join(script))
    order,copies,t,h_equal=records(output,'@@V5 ')[0]
    require(realization['automorphism_order']==str(order),'exact 35!')
    require(realization['copies']==str(copies),'complete-host copies')
    require(realization['copy_transitive']==t and h_equal,'copy action')
    require(realization['covers_host'] and realization['fusion_partition']==[0]*7,'coverage/fusion')
    for prefix,actual in [('@@CENT ',central['order']),('@@LOOP ',loop['automorphism_order'])]:
        size,equal=records(output,prefix)[0];require(equal and str(size)==actual,prefix)
    report=dict(passed=True,timestamp_utc=datetime.now(timezone.utc).isoformat(),
                gap_version=records(output,'@@META ')[0][0],engine_executable_sha256=hashlib.sha256(args.caylex.read_bytes()).hexdigest(),
                host_order=str(order),induced_copies=copies,restricted_group_order='5040',centralizer_order=central['order'],loop_automorphism_order=loop['automorphism_order'])
    args.output.parent.mkdir(parents=True,exist_ok=True)
    args.output.write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8')
    print(json.dumps(report,indent=2))


if __name__=='__main__':main()
