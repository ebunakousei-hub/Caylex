"""GAP timings for the shared deep-query and nonprefix-stabilizer workloads."""
import argparse
import csv
import json
from pathlib import Path
import statistics
from cases import cycle, compose
from gap_common import find_gap, gap_group, gap_permutation, records, run_gap


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--gap")
    parser.add_argument("--rust-csv",type=Path,required=True)
    parser.add_argument("--repeats",type=int,default=7)
    parser.add_argument("--output",type=Path,required=True)
    args=parser.parse_args()
    if args.repeats<1:
        parser.error("--repeats must be positive")
    rows={r["case"]:r for r in csv.DictReader(args.rust_csv.read_text(encoding="utf-8-sig").splitlines())}
    script=['Print("@@META ",[GAPInfo.Version],"\\n");;',
            f'G:={gap_group([cycle(257)])};; S:=StabChain(G,rec(random:=1000));; SetStabChainMutable(G,StructuralCopy(S));;']
    swap=cycle(257,[0,1])
    for mixed in [False,True]:
        name="C257-deep-mixed" if mixed else "C257-deep-positive"
        queries=[]
        for i in range(256):
            exponent=64+(i*73)%129
            p=[(x+exponent)%257 for x in range(257)]
            queries.append(compose(p,swap) if mixed and i%2 else p)
        script += ['qs:=['+','.join(gap_permutation(p) for p in queries)+'];;',
                   'expected:='+json.dumps([not mixed or i%2==0 for i in range(256)])+';;',
                   'if List(qs,q->q in G)<>expected then Error("query workload mismatch"); fi;;',
                   'times:=[];;',f'for r in [1..{args.repeats}] do',
                   't:=NanosecondsSinceEpoch(); for k in [1..4] do for q in qs do found:=q in G; od; od;',
                   'Add(times,QuoInt(NanosecondsSinceEpoch()-t,1024)); od;;',
                   f'Print("@@DEEP [\\"{name}\\",",times,"]\\n");;']
    gens=[cycle(16,[0,1,2]),cycle(16,range(1,16))]
    script += [f'G:={gap_group(gens)};; StabChain(G);; H:=Stabilizer(G,[16,6,10],OnTuples);;',
               'if Size(H)<>3113510400 then Error("stabilizer order mismatch"); fi;;',
               'times:=[];;',f'for r in [1..{args.repeats}] do',
               't:=NanosecondsSinceEpoch(); H:=Stabilizer(G,[16,6,10],OnTuples); Add(times,NanosecondsSinceEpoch()-t); od;;',
               'Print("@@DEEP [\\"A16-nonprefix-stabilizer\\",",times,"]\\n");;']
    output=run_gap(find_gap(args.gap),"\n".join(script))
    results=[]
    for name,samples in records(output,"@@DEEP "):
        results.append(dict(name=name,rust_ns=int(rows[name]["median_ns"]),gap_ns=statistics.median(samples),gap_samples_ns=samples))
    if len(results)!=3:
        raise RuntimeError("missing GAP deep workload results")
    report=dict(gap_version=records(output,"@@META ")[0][0],repeats=args.repeats,
                caveats=["Elapsed time; process startup, input parsing and input group construction excluded.",
                         "GAP query batches include interpreted loop and generic dispatch costs.",
                         "GAP uses OnTuples for the same pointwise stabilizer; internal algorithms differ."],results=results)
    args.output.parent.mkdir(parents=True,exist_ok=True)
    args.output.write_text(json.dumps(report,indent=2)+"\n",encoding="utf-8")
    print(json.dumps(report,indent=2))


if __name__=="__main__":
    main()
