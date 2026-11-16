"""Verify the public composite-action and extra-vertex CLI against GAP."""
import argparse
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import random

from gap_common import caylex, default_caylex, find_gap, gap_group, gap_permutation, records, run_gap
from validate_v5 import digest


def set_of(items):
    return {'set': items}


def tuple_of(items):
    return {'tuple': items}


def tagged(value):
    """Translate the JSON grammar into an independent GAP action on lists."""
    if isinstance(value, int):
        return [0, value + 1]
    kind, data = next(iter(value.items()))
    if kind == 'const':
        return [1, data]
    return [2 if kind == 'set' else 3, [tagged(item) for item in data]]


def gap_object(action, value):
    if action == 'OnTagged':
        return f'OnTagged({json.dumps(tagged(value))},())'
    rows = [[i + 1 for i in row[next(iter(row))]] for row in value[next(iter(value))]]
    inner = 'Set' if action in ('OnSetsSets', 'OnTuplesSets') else 'ShallowCopy'
    output = f'List({json.dumps(rows)},{inner})'
    return f'Set({output})' if action != 'OnTuplesSets' else output


def request(n, gens, op, **kwargs):
    return dict(degree=n, generators=gens, operation=op, **kwargs)


def fixtures():
    rng = random.Random(20261116)
    structures = []
    graphs = []
    for n in range(3, 8):
        cycle = list(range(1, n)) + [0]
        swap = [1, 0, *range(2, n)]
        reflection = [(-i) % n for i in range(n)]
        for gens in [[cycle, swap], [cycle, reflection], []]:
            rotation = cycle if gens else list(range(n))
            rows = [rng.choices(range(n), k=rng.randrange(4)) for _ in range(4)]
            moved = [[rotation[x] for x in row] for row in rows]
            for action, outer, inner in [
                ('OnSetsSets', set_of, set_of),
                ('OnSetsTuples', set_of, tuple_of),
                ('OnTuplesSets', tuple_of, set_of),
            ]:
                left = outer([inner(row) for row in rows])
                right = outer([inner(row) for row in moved])
                structures.append((action, request(n, gens, 'structure_stabilizer', object=left)))
                structures.append((action, request(n, gens, 'structure_transporter', left=left, right=right)))
                structures.append((action, request(n, gens, 'structure_transporter', left=left, right=outer([]))))
        gens = [cycle, swap]
        left = set_of([tuple_of([{'const': 2**64 - 1}, set_of([0, 1, 1])]), tuple_of([{'const': 7}, 0])])
        right = set_of([tuple_of([{'const': 2**64 - 1}, set_of([1, 2])]), tuple_of([{'const': 7}, 1])])
        structures.append(('OnTagged', request(n, gens, 'structure_stabilizer', object=left)))
        structures.append(('OnTagged', request(n, gens, 'structure_transporter', left=left, right=right)))
        structures.append(('OnTagged', request(n, gens, 'structure_transporter', left=left, right=tuple_of([]))))
        # A circulant incidence digraph with loops and parallel arc colours.
        colors = [0] * (2*n)  # the ambient/extra split is independent of this colour
        arcs = [[i+n, (i+j) % n, c] for i in range(n) for j, c in [(0, 4), (0, 9), (1, 4)]]
        arcs += [[i+n, i+n, 5] for i in range(n)]
        for generators in [gens, [cycle, reflection]]:
            graphs.append(request(n, generators, 'extra_vertex_stabilizer', vertex_colors=colors, arcs=arcs))
    n = 7
    gens = [list(range(1, n)) + [0], [1, 0, *range(2, n)]]
    lines = [[(i+j) % n for j in [0, 1, 3]] for i in range(n)]
    structures.append(('OnSetsSets', request(n, gens, 'structure_stabilizer', object=set_of([set_of(row) for row in lines]))))
    graphs.append(request(n, gens, 'extra_vertex_stabilizer', vertex_colors=[0]*14,
                          arcs=[[n+i, v, 0] for i, row in enumerate(lines) for v in row]))
    return structures, graphs


def arc_incidence_graph(case):
    """Replace each coloured arc by a vertex of an independent colour class."""
    n = case['degree']
    colors = [(int(v >= n), c) for v, c in enumerate(case['vertex_colors'])]
    neighbors = [[] for _ in colors]
    for a, b, color in sorted(set(map(tuple, case['arcs']))):
        neighbors[a].append(len(neighbors) + 1)
        neighbors.append([b + 1])
        colors.append((2, color))
    palette = {key: i for i, key in enumerate(sorted(set(colors)), 1)}
    return neighbors, [palette[key] for key in colors]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--gap')
    parser.add_argument('--caylex', type=Path, default=default_caylex())
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    structures, graphs = fixtures()
    requests = [case for _, case in structures] + graphs
    answers = caylex(args.caylex, 'search', requests)
    assert len(answers) == len(requests)
    script = [
        'if LoadPackage("digraphs")=fail then Error("Digraphs required"); fi;;',
        'Print("@@META ",[GAPInfo.Version],"\\n");;',
        '''OnTagged:=function(obj,g) local k,items;
        k:=obj[1];
        if k=0 then return [0,obj[2]^g]; fi;
        if k=1 then return obj; fi;
        items:=List(obj[2],x->OnTagged(x,g));
        if k=2 then return [k,Set(items)]; fi;
        return [k,items];
        end;;''',
    ]
    for i, (action, case) in enumerate(structures):
        answer = answers[i]
        script.append(f'G:={gap_group(case["generators"])};;')
        if case['operation'] == 'structure_stabilizer':
            obj = gap_object(action, case['object'])
            script.append(f'H:=Stabilizer(G,{obj},{action});;')
            condition = f'H={gap_group(answer["generators"])} and Size(H)={int(answer["order"])}'
        else:
            left, right = (gap_object(action, case[key]) for key in ('left', 'right'))
            script.append(f'L:={left};;R:={right};;w:=RepresentativeAction(G,L,R,{action});;')
            if answer['permutation'] is None:
                condition = 'w=fail'
            else:
                script.append(f'p:={gap_permutation(answer["permutation"])};;')
                condition = f'w<>fail and p in G and {action}(L,p)=R'
        script.append(f'Print("@@CHECK [{i},",{condition},"]\\n");;')
    for i, case in enumerate(graphs, len(structures)):
        neighbors, colors = arc_incidence_graph(case)
        answer = answers[i]
        script += [
            f'A:=AutomorphismGroup(Digraph({neighbors}),{colors});;D:=[1..{case["degree"]}];;',
            f'G:={gap_group(case["generators"])};;H:=Intersection(G,Action(A,D));;',
            f'Print("@@CHECK [{i},",H={gap_group(answer["generators"])} and Size(H)={int(answer["order"])},"]\\n");;',
        ]
    output = run_gap(find_gap(args.gap), '\n'.join(script))
    checks = records(output, '@@CHECK ')
    assert [i for i, _ in checks] == list(range(len(requests)))
    for i, valid in checks:
        assert valid, (requests[i], answers[i])
    transporters = [answer for answer in answers if answer['operation'] == 'structure_transporter']
    report = dict(
        passed=True, timestamp_utc=datetime.now(timezone.utc).isoformat(),
        gap_version=records(output, '@@META ')[0][0],
        composite_stabilizers=len(structures)-len(transporters),
        composite_transporters=len(transporters),
        transporter_witnesses=sum(answer['permutation'] is not None for answer in transporters),
        projected_digraph_stabilizers=len(graphs),
        actions=sorted({action for action, _ in structures}),
        fixture_sha256=hashlib.sha256(json.dumps(requests, sort_keys=True).encode()).hexdigest(),
        engine_executable_sha256=digest(args.caylex),
    )
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(report, indent=2)+'\n', encoding='utf-8')
    print(json.dumps(report, indent=2))


if __name__ == '__main__':
    main()
