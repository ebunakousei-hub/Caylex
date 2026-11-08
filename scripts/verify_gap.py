"""Compare Rust with GAP, including subgroup certificates in both directions.

No check is skipped silently: Digraphs is required unless --skip-graphs is set.
"""
import argparse
from datetime import datetime, timezone
import json
import hashlib
from pathlib import Path
import sys

from cases import graph_cases, group_cases, permutation_cases
from gap_common import caylex, default_caylex, find_gap, gap_group, gap_permutation, records, run_gap


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--gap")
    parser.add_argument("--caylex", type=Path, default=default_caylex())
    parser.add_argument("--seed", type=int, default=20261108)
    parser.add_argument("--random-cases", type=int, default=64)
    parser.add_argument("--skip-graphs", action="store_true")
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    if args.random_cases < 0:
        parser.error("--random-cases must be nonnegative")
    gap = find_gap(args.gap)
    groups = group_cases(args.seed, args.random_cases)
    operations = permutation_cases(args.seed, max(64, args.random_cases))
    graphs = [] if args.skip_graphs else graph_cases(args.seed, args.random_cases)
    rust_groups = caylex(args.caylex, "group", groups)
    rust_ops = caylex(args.caylex, "perm", operations)
    rust_graphs = caylex(args.caylex, "graph", graphs) if graphs else []
    # Emit JSON ourselves: GAP booleans and integer lists already have JSON syntax.
    script = ['Print("@@META ", [GAPInfo.Version], "\\n");;']
    for i, (case, actual) in enumerate(zip(groups, rust_groups)):
        script += [f'G:={gap_group(case["generators"])};;',
                   'StabChain(G,rec(random:=1000));;',
                   'qs:=[' + ','.join(gap_permutation(p) for p in case["queries"]) + '];;',
                   'sg:=[' + ','.join(gap_permutation(p) for p in actual["strong_generators"]) + '];;',
                   f'pts:={json.dumps([p+1 for p in case["stabilizer_points"]])};;',
                   f'Print("@@GROUP [{i},",Size(G),",",List(qs,q->q in G),",",List(pts,p->Size(Stabilizer(G,p))),",",ForAll(sg,q->q in G),"]\\n");;']
        for j, stab in enumerate(actual["stabilizers"]):
            script += [f'H:={gap_group(stab["generators"])};;',
                       f'Print("@@STAB [",{i},",",{j},",", H=Stabilizer(G,{stab["point"]+1}),"]\\n");;']
    for i, case in enumerate(operations):
        script += [f'p:={gap_permutation(case["left"])};; q:={gap_permutation(case["right"])};;',
                   f'pts:=[1..{len(case["left"])}];;',
                   f'Print("@@PERM [",{i},",",List(pts,x->x^(p*q)-1),",",List(pts,x->x^(p^-1)-1),",",List(pts,x->x^(p^({case["exponent"]}))-1),"]\\n");;']
    if graphs:
        script += ['if LoadPackage("digraphs")=fail then Error("Digraphs required"); fi;;']
        for i, (case, actual) in enumerate(zip(graphs, rust_graphs)):
            n = case["degree"]
            neighbors = [[] for _ in range(n)]
            for a, b in case["edges"]:
                neighbors[a].append(b+1)
                neighbors[b].append(a+1)
            # Digraphs vertex colors are positive integers; normalize arbitrary
            # u32 labels to a consecutive palette while preserving equality.
            colors = case.get("colors", [0] * n)
            palette = {c:i+1 for i,c in enumerate(sorted(set(colors)))}
            colors = [palette[c] for c in colors]
            script += [f'D:=Digraph({json.dumps(neighbors)});;',
                       f'G:=AutomorphismGroup(D,{json.dumps(colors)});;',
                       f'H:={gap_group(actual["generators"])};;',
                       f'Print("@@GRAPH [{i},",Size(G),",",G=H,"]\\n");;']
    output = run_gap(gap, "\n".join(script))
    gap_groups = records(output, "@@GROUP ")
    gap_stabs = records(output, "@@STAB ")
    gap_ops = records(output, "@@PERM ")
    gap_graphs = records(output, "@@GRAPH ")
    require(len(gap_groups) == len(groups), "missing GAP group results")
    for i, order, contains, stabilizers, strong_valid in gap_groups:
        actual = rust_groups[i]
        require(str(order) == actual["order"], f'{groups[i]["name"]}: order')
        require(contains == actual["contains"], f'{groups[i]["name"]}: membership')
        require([str(n) for n in stabilizers] == [s["order"] for s in actual["stabilizers"]], f'{groups[i]["name"]}: stabilizer order')
        require(strong_valid, f'{groups[i]["name"]}: invalid strong generator')
    require(len(gap_stabs) == sum(len(c["stabilizer_points"]) for c in groups), "missing stabilizer equality results")
    require(all(equal for _, _, equal in gap_stabs), "GAP stabilizer groups differ")
    require(len(gap_ops) == len(operations), "missing GAP permutation results")
    for i, compose, inverse, power in gap_ops:
        require(rust_ops[i] == dict(compose=compose, inverse=inverse, power=power), f"permutation operation {i}")
    require(len(gap_graphs) == len(graphs), "missing GAP graph results")
    for i, order, equal in gap_graphs:
        require(str(order) == rust_graphs[i]["automorphism_order"] and equal, f'{graphs[i]["name"]}: automorphism group')
    meta = records(output, "@@META ")
    report = dict(passed=True, timestamp_utc=datetime.now(timezone.utc).isoformat(),
                  seed=args.seed, gap_version=meta[0][0] if meta else "unknown",
                  group_cases=len(groups), stabilizer_equalities=len(gap_stabs),
                  membership_queries=sum(len(c["queries"]) for c in groups),
                  permutation_cases=len(operations), graph_cases=len(graphs),
                  cache_budgets=sorted(set(c.get("transversal_cache_bytes", 8*1024*1024) for c in groups)),
                  gap_random_seed=20261108,
                  engine_executable_sha256=hashlib.sha256(args.caylex.read_bytes()).hexdigest(),
                  graph_checks_skipped=args.skip_graphs,
                  groups=[dict(name=c["name"], order=r["order"]) for c,r in zip(groups,rust_groups)])
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({k:v for k,v in report.items() if k != "groups"}, indent=2))


if __name__ == "__main__":
    try:
        main()
    except (RuntimeError, AssertionError) as error:
        print(f"verification failed: {error}", file=sys.stderr)
        sys.exit(1)
