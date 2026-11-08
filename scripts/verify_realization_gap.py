"""Check full host groups, copy transitivity, H and fusion with GAP/Digraphs.

Induced copies are independently enumerated here for tiny probes/hosts. GAP
computes the full automorphism group and its exact actions, not just its order.
"""
import argparse
from datetime import datetime, timezone
import hashlib
import itertools
import json
from pathlib import Path
import random

from gap_common import caylex, default_caylex, find_gap, gap_group, records, run_gap
from verify_gap import require


def graph6(n, edges):
    bits = [int((a, b) in edges) for b in range(1, n) for a in range(b)]
    bits += [0] * (-len(bits) % 6)
    return chr(n + 63) + "".join(chr(63 + sum(bits[i+j] << (5-j) for j in range(6)))
                                for i in range(0, len(bits), 6))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--gap")
    parser.add_argument("--caylex", type=Path, default=default_caylex())
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    rng = random.Random(20261108)
    probes = [(2, {(0, 1)}), (2, set()), (3, {(0, 1), (1, 2)}),
              (3, {(0, 1), (0, 2), (1, 2)})]
    cases, hosts = [], []
    for n in range(7):
        pairs = list(itertools.combinations(range(n), 2))
        masks = range(1 << len(pairs)) if len(pairs) <= 3 else sorted(
            {0, (1 << len(pairs)) - 1, *[rng.randrange(1 << len(pairs)) for _ in range(12)]})
        for mask in masks:
            edges = {e for i, e in enumerate(pairs) if mask >> i & 1}
            for k, y in probes:
                copies = []
                for subset in itertools.combinations(range(n), k):
                    if any(all(((a,b) in y) == (tuple(sorted((p[a],p[b]))) in edges)
                               for a,b in itertools.combinations(range(k),2))
                           for p in itertools.permutations(subset)):
                        copies.append(subset)
                cases.append(dict(probe_graph6=graph6(k,y),host_graph6=graph6(n,edges)))
                hosts.append((n,edges,k,y,copies))
    actual = caylex(args.caylex, "realize", cases)
    script = ['LoadPackage("digraphs");;', 'Print("@@META ",[GAPInfo.Version],"\\n");;']
    for i, ((n,edges,k,y,copies), result) in enumerate(zip(hosts,actual)):
        require(result["copies"] == str(len(copies)), f"copy count {i}")
        covered = set(itertools.chain.from_iterable(copies))
        require(result["covers_host"] == (bool(copies) and len(covered)==n), f"coverage {i}")
        rows = [[b+1 for b in range(n) if tuple(sorted((a,b))) in edges] for a in range(n)]
        script += [f'G:=AutomorphismGroup(Digraph({rows}));;']
        if not copies:
            require(result["marking"] is None and not result["copy_transitive"],f"empty {i}")
            script += [f'Print("@@REAL [{i},",Size(G),",false,true,true]\\n");;']
            continue
        f0 = result["marking"]
        require(len(set(f0))==k and all(((a,b) in y)==(tuple(sorted((f0[a],f0[b]))) in edges)
                    for a,b in itertools.combinations(range(k),2)), f"marking {i}")
        pi = result["fusion_partition"]
        simultaneous_fusion = ' and '.join(
            f'({str(pi[a]==pi[b]).lower()}=(ForAny(Orbits(G,[1..{n}]),O->{f0[a]+1} in O and {f0[b]+1} in O)))'
            for a,b in itertools.combinations(range(k),2))
        script += [f'f:={[v+1 for v in f0]};;',
                   'H:=Action(Stabilizer(G,Set(f),OnSets),f,OnPoints);;',
                   f'T:=Length(Orbit(G,Set(f),OnSets))={len(copies)};;',
                   f'Print("@@REAL [{i},",Size(G),",",T,",",H={gap_group(result["subgroup_generators"])},",",{simultaneous_fusion},"]\\n");;']
    output = run_gap(find_gap(args.gap), "\n".join(script))
    checked = records(output,"@@REAL ")
    require(len(checked)==len(cases),"missing GAP realization records")
    for i,size,t,h_equal,pi_equal in checked:
        require(actual[i]["automorphism_order"]==str(size),f"Aut order {i}")
        require(actual[i]["copy_transitive"]==t and h_equal and pi_equal,f"action/type {i}")
    report = dict(passed=True,timestamp_utc=datetime.now(timezone.utc).isoformat(),
                  seed=20261108,gap_version=records(output,"@@META ")[0][0],
                  cases=len(cases),nonempty_types=sum(bool(h[-1]) for h in hosts),
                  checks=["independent induced subsets","coverage","full Aut(host) order",
                          "copy transitivity under full Aut(host)","restricted stabilizer subgroup equality",
                          "fusion under the same marking"],
                  engine_executable_sha256=hashlib.sha256(args.caylex.read_bytes()).hexdigest())
    args.output.parent.mkdir(parents=True,exist_ok=True)
    args.output.write_text(json.dumps(report,indent=2)+"\n",encoding="utf-8")
    print(json.dumps(report,indent=2))


if __name__ == "__main__":
    main()
