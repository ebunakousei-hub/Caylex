"""Check structural automorphism groups and structural canonical forms against GAP/Digraphs.

Every structural group must equal GAP's AutomorphismGroup as a group, and two
graphs must share a structural canonical code exactly when GAP finds them
isomorphic. The reported isomorphism is checked edge by edge in GAP.
"""
import argparse
from datetime import datetime, timezone
import json
from pathlib import Path
import random
import subprocess
from gap_common import ROOT, find_gap, gap_group, gap_permutation, records, run_gap, default_caylex
from validate_v5 import digest

DATASET = ROOT/'datasets/structure_audit.json'


def cycle(n):
    return [[i, (i+1) % n] for i in range(n)] if n > 2 else ([[0, 1]] if n == 2 else [])


def union(parts):
    n, edges, colors = 0, [], []
    for size, part_edges, part_colors in parts:
        edges += [[a+n, b+n] for a, b in part_edges]
        colors += part_colors
        n += size
    return n, edges, colors


def plain(n, edges):
    return n, edges, [0]*n


def complement(n, edges):
    present = {(min(a, b), max(a, b)) for a, b in edges}
    return [[a, b] for a in range(n) for b in range(a+1, n) if (a, b) not in present]


def blow_up(n, edges, sizes, clique):
    start = [0]
    for size in sizes:
        start.append(start[-1]+size)
    out = [[i, j] for a, b in edges for i in range(start[a], start[a+1]) for j in range(start[b], start[b+1])]
    for v in range(n):
        if clique[v]:
            out += [[i, j] for i in range(start[v], start[v+1]) for j in range(i+1, start[v+1])]
    return start[-1], out


def random_edges(n, p, rng):
    return [[a, b] for a in range(n) for b in range(a+1, n) if rng.random() < p]


def cograph(n, rng):
    parts, edges = [[v] for v in range(n)], []
    while len(parts) > 1:
        a = parts.pop(rng.randrange(len(parts)))
        b = parts.pop(rng.randrange(len(parts)))
        if rng.random() < 0.5:
            edges += [[x, y] for x in a for y in b]
        parts.append(a+b)
    return edges


def shuffled(case, rng, name):
    n = case['degree']
    p = list(range(n))
    rng.shuffle(p)
    colors = [0]*n
    for v in range(n):
        colors[p[v]] = case['colors'][v]
    return dict(name=name, degree=n, edges=[[p[a], p[b]] for a, b in case['edges']], colors=colors)


def substitute(quotient, modules):
    """Substitute modules[i] (n, edges, colors) for vertex i of quotient."""
    k, quotient_edges, _ = quotient
    start = [0]
    for n, _, _ in modules:
        start.append(start[-1]+n)
    edges, colors = [], []
    for i, (n, inner, inner_colors) in enumerate(modules):
        edges += [[a+start[i], b+start[i]] for a, b in inner]
        colors += inner_colors
    edges += [[x, y] for a, b in quotient_edges for x in range(start[a], start[a+1]) for y in range(start[b], start[b+1])]
    return start[k], edges, colors


def cases():
    rng = random.Random(20261110)
    petersen = [[i, (i+1) % 5] for i in range(5)]+[[i+5, (i+2) % 5+5] for i in range(5)]+[[i, i+5] for i in range(5)]
    k33 = [[a, b] for a in range(3) for b in range(3, 6)]
    prism = [[i, (i+1) % 3] for i in range(3)]+[[i+3, (i+1) % 3+3] for i in range(3)]+[[i, i+3] for i in range(3)]
    cube = [[v, v | (1 << b)] for v in range(8) for b in range(3) if not v & (1 << b)]
    wagner = [[v, (v+1) % 8] for v in range(8)]+[[v, v+4] for v in range(4)]
    named = [
        ('empty-domain', (0, [], [])),
        ('single', plain(1, [])),
        ('edgeless-9', plain(9, [])),
        ('complete-9', plain(9, complement(9, []))),
        ('8xC5', union([plain(5, cycle(5))]*8)),
        ('5xPetersen', union([plain(10, petersen)]*5)),
        ('12xK2', union([plain(2, [[0, 1]])]*12)),
        ('6xK4', union([plain(4, complement(4, []))]*6)),
        ('3xK33+3xprism', union([plain(6, k33), plain(6, prism)]*3)),
        ('2xQ3+3xWagner', union([plain(8, cube)]*2+[plain(8, wagner)]*3)),
        ('C3..C10', union([plain(k, cycle(k)) for k in range(3, 11)])),
        ('2C3+C6+2K1+K2', union([plain(3, cycle(3))]*2+[plain(6, cycle(6)), plain(1, []), plain(1, []), plain(2, [[0, 1]])])),
        ('coloured-C4-copies', union([(4, cycle(4), c) for c in ([0]*4, [0, 1, 0, 1], [0]*4, [1, 0, 1, 0], [1, 1, 0, 0])])),
        ('star-20', plain(20, [[0, v] for v in range(1, 20)])),
        ('K4,4,4', plain(12, complement(12, union([plain(4, [])]*3)[1]))),
        ('wheel-9', plain(9, cycle(8)+[[8, v] for v in range(8)])),
    ]
    for name in ['8xC5', '5xPetersen', '3xK33+3xprism', 'C3..C10', '2C3+C6+2K1+K2']:
        n, edges, colors = dict(named)[name]
        named.append(('co-'+name, (n, complement(n, edges), colors)))
    for i in range(16):
        base_n = rng.randrange(4, 9)
        base = cycle(base_n) if i % 3 == 0 else random_edges(base_n, 0.5, rng)
        n, edges = blow_up(base_n, base, [rng.randrange(1, 4) for _ in range(base_n)], [rng.random() < 0.5 for _ in range(base_n)])
        named.append((f'twins-{i}', (n, edges, [rng.randrange(2) for _ in range(n)] if i % 4 == 1 else [0]*n)))
    for i in range(12):
        n = rng.randrange(5, 30)
        named.append((f'cograph-{i}', plain(n, cograph(n, rng))))
    for i in range(24):
        n = rng.randrange(1, 14)
        named.append((f'random-{i}', (n, random_edges(n, rng.choice([0.2, 0.35, 0.5, 0.7]), rng), [rng.randrange(3) for _ in range(n)] if i % 2 else [0]*n)))
    for i in range(8):
        k = rng.randrange(2, 5)
        parts = []
        for _ in range(k):
            n = rng.randrange(2, 7)
            piece = plain(n, random_edges(n, 0.5, rng))
            parts += [piece]*rng.randrange(1, 3)
        named.append((f'random-union-{i}', union(parts)))
    # Modules that are not twin classes, at prime nodes (0.6.6).
    p4 = plain(4, [[0, 1], [1, 2], [2, 3]])
    c5 = plain(5, cycle(5))
    bull = plain(5, [[0, 1], [1, 2], [2, 0], [1, 3], [2, 4]])
    named += [('P4[P4]', substitute(p4, [p4]*4)),
              ('C5[P4]', substitute(c5, [p4]*5)),
              ('Petersen[C5]', substitute(plain(10, petersen), [c5]*10)),
              ('C5[P4[P4]]', substitute(c5, [substitute(p4, [p4]*4)]*5)),
              ('bull[C5,P4,P4,K2,K1]', substitute(bull, [c5, p4, p4, plain(2, [[0, 1]]), plain(1, [])]))]
    for i in range(10):
        quotient = rng.choice([p4, c5, bull, plain(10, petersen)])
        template = plain(rng.randrange(3, 6), [])
        template = (template[0], random_edges(template[0], 0.5, rng), template[2])
        modules = [template if i % 2 == 0 else (lambda n: plain(n, random_edges(n, 0.5, rng)))(rng.randrange(1, 6)) for _ in range(quotient[0])]
        n, edges, colors = substitute(quotient, modules)
        named.append((f'modules-{i}', (n, edges, [rng.randrange(2) for _ in range(n)] if i % 3 == 1 else colors)))
    graphs = [dict(name=name, degree=n, edges=edges, colors=colors) for name, (n, edges, colors) in named]
    # Input order must not matter: analyse a shuffled copy, never the tidy one.
    graphs = [shuffled(g, rng, g['name']) for g in graphs]
    pairs = []
    base = len(graphs)
    # Isomorphic pairs: an independent relabelling of each graph.
    for i in range(base):
        graphs.append(shuffled(graphs[i], rng, graphs[i]['name']+'/relabelled'))
        pairs.append([i, len(graphs)-1])
    # Near misses with equal vertex and edge counts: move one edge.
    for i in range(base):
        g = graphs[i]
        missing = complement(g['degree'], g['edges'])
        if g['edges'] and missing:
            edges = [e for e in g['edges']]
            edges[rng.randrange(len(edges))] = rng.choice(missing)
            graphs.append(dict(name=g['name']+'/edge-moved', degree=g['degree'], edges=edges, colors=g['colors']))
            pairs.append([i, len(graphs)-1])
    # Classical confusable pairs.
    for left, right in [('3xK33+3xprism', '2xQ3+3xWagner'), ('8xC5', 'co-8xC5')]:
        names = [g['name'] for g in graphs]
        pairs.append([names.index(left), names.index(right)])
    two_triangles = dict(name='2xC3', degree=6, edges=[[0, 1], [1, 2], [2, 0], [3, 4], [4, 5], [5, 3]], colors=[0]*6)
    hexagon = dict(name='C6', degree=6, edges=cycle(6), colors=[0]*6)
    graphs += [two_triangles, hexagon]
    pairs.append([len(graphs)-2, len(graphs)-1])
    return dict(graphs=graphs, pairs=pairs, normalizers=normalizer_cases(rng))


def normalizer_cases(rng):
    """Regular elementary abelian subgroups on relabelled points, in several ambient groups."""
    out = []
    for p, d in [(2, 2), (2, 3), (3, 2), (2, 4), (5, 2), (3, 3), (2, 5)]:
        n = p**d
        q = list(range(n))
        rng.shuffle(q)
        inverse = [0]*n
        for i, x in enumerate(q):
            inverse[x] = i
        subgroup = []
        for i in range(d):
            step = p**i
            t = [x-(x//step % p)*step+((x//step % p+1) % p)*step for x in range(n)]
            subgroup.append([q[t[inverse[x]]] for x in range(n)])
        cycle = [(x+1) % n for x in range(n)]
        swap = [1, 0]+list(range(2, n))
        alternating = [[{0: 1, 1: k, k: 0}.get(x, x) for x in range(n)] for k in range(2, n)]
        random_pair = []
        for _ in range(2):
            r = list(range(n))
            rng.shuffle(r)
            random_pair.append(r)
        for name, ambient in [('Sym', [cycle, swap]), ('Alt', alternating), ('random', random_pair), ('self', subgroup)]:
            out.append(dict(name=f'{name}({n})>C{p}^{d}', degree=n, subgroup=subgroup, ambient=ambient))
    return out


def gap_digraph(case):
    n = case['degree']
    neighbors = [[] for _ in range(n)]
    for a, b in case['edges']:
        neighbors[a].append(b+1)
        neighbors[b].append(a+1)
    palette = {c: i+1 for i, c in enumerate(sorted(set(case['colors'])))}
    return json.dumps(neighbors), json.dumps([palette[c] for c in case['colors']])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--gap')
    parser.add_argument('--caylex', type=Path, default=default_caylex())
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--write-dataset', action='store_true', help='Regenerate the fixture instead of requiring it to match')
    args = parser.parse_args()
    inputs = cases()
    if args.write_dataset:
        DATASET.write_text(json.dumps(inputs)+'\n', encoding='utf-8')
    assert json.loads(DATASET.read_text(encoding='utf-8')) == inputs, 'structure fixture changed'
    binary = ROOT/'target/release/examples/audit_structure.exe'
    actual = json.loads(subprocess.check_output([str(binary), str(DATASET)], encoding='utf-8'))
    graphs, results = inputs['graphs'], actual['graphs']
    assert len(results) == len(graphs) and len(actual['pairs']) == len(inputs['pairs'])
    script = ['if LoadPackage("digraphs")=fail then Error("Digraphs required"); fi;;',
              'Print("@@META ",[GAPInfo.Version],"\\n");;']
    for i, (case, answer) in enumerate(zip(graphs, results)):
        assert answer['order'] == answer['generic_order'], case['name']
        assert answer['certified'] >= 1, case['name']
        neighbors, colors = gap_digraph(case)
        # Digraphs rejects an empty colouring; the empty graph has the trivial group.
        aut = 'Group(())' if case['degree'] == 0 else f'AutomorphismGroup(D,{colors})'
        script += [f'D:=Digraph({neighbors});;G:={aut};;H:={gap_group(answer["generators"])};;',
                   f'Print("@@AUT [{i},\\"",String(Size(G)),"\\",",G=H,"]\\n");;']
    for k, (pair, answer) in enumerate(zip(inputs['pairs'], actual['pairs'])):
        assert answer['structural_equal'] == answer['generic_equal'], pair
        left, right = graphs[pair[0]], graphs[pair[1]]
        n1, c1 = gap_digraph(left)
        n2, c2 = gap_digraph(right)
        # Compare colour values, not palettes: translate both through one table.
        palette = {c: i+1 for i, c in enumerate(sorted(set(left['colors']) | set(right['colors'])))}
        c1 = json.dumps([palette[c] for c in left['colors']])
        c2 = json.dumps([palette[c] for c in right['colors']])
        script += [f'D1:=Digraph({n1});;D2:=Digraph({n2});;c1:={c1};;c2:={c2};;',
                   'iso:=DigraphNrVertices(D1)=DigraphNrVertices(D2) and Collected(c1)=Collected(c2) and (DigraphNrVertices(D1)=0 or IsIsomorphicDigraph(D1,D2,c1,c2));;']
        if answer['isomorphism'] is None:
            script += ['valid:=true;;']
        else:
            script += [f'p:={gap_permutation(answer["isomorphism"])};;',
                       'valid:=ForAll(DigraphVertices(D1),v->c2[v^p]=c1[v]) and Set(DigraphEdges(D1),e->OnTuples(e,p))=Set(DigraphEdges(D2));;']
        script += [f'Print("@@ISO [{k},",iso,",",valid,"]\\n");;']
    assert len(actual['normalizers']) == len(inputs['normalizers'])
    for k, (case, answer) in enumerate(zip(inputs['normalizers'], actual['normalizers'])):
        affine = 'true' if answer['affine_generators'] is None else f'Normalizer(SymmetricGroup({case["degree"]}),H)={gap_group(answer["affine_generators"])}'
        factors = json.dumps(answer['factors'])
        script += [f'G:={gap_group(case["ambient"])};;H:={gap_group(case["subgroup"])};;N:=Normalizer(G,H);;',
                   f'Print("@@NORM [{k},\\"",String(Size(N)),"\\",",N={gap_group(answer["generators"])},",",{affine},",",Collected(FactorsInt(Size(N)))={factors},"]\\n");;']
    output = run_gap(find_gap(args.gap), '\n'.join(script), timeout=600)
    automorphisms = records(output, '@@AUT ')
    isomorphisms = records(output, '@@ISO ')
    assert len(automorphisms) == len(graphs) and len(isomorphisms) == len(inputs['pairs'])
    for i, order, equal in automorphisms:
        assert order == results[i]['order'] and equal, (graphs[i]['name'], order, results[i]['order'])
    for k, iso, valid in isomorphisms:
        assert iso == actual['pairs'][k]['structural_equal'] and valid, (inputs['pairs'][k], iso)
    normalizers = records(output, '@@NORM ')
    assert len(normalizers) == len(inputs['normalizers'])
    for k, order, equal, affine_equal, factors_equal in normalizers:
        answer = actual['normalizers'][k]
        assert order == answer['order'] and equal and affine_equal and factors_equal, inputs['normalizers'][k]['name']
        assert answer['affine_order'] is not None, inputs['normalizers'][k]['name']
    report = dict(passed=True, timestamp_utc=datetime.now(timezone.utc).isoformat(),
                  gap_version=records(output, '@@META ')[0][0],
                  normalizer_cases=len(normalizers),
                  normalizers_without_search=sum(a['early_exits'] for a in actual['normalizers']),
                  structural_canonical_code_version=actual['structural_canonical_code_version'],
                  graph_cases=len(graphs), group_equalities=len(automorphisms),
                  decomposed_graphs=sum(r['decomposed'] for r in results),
                  graphs_without_generic_search=sum(r['generic_searches'] == 0 for r in results),
                  union_nodes=sum(r['union_nodes'] for r in results), join_nodes=sum(r['join_nodes'] for r in results),
                  twin_nodes=sum(r['twin_nodes'] for r in results),
                  module_nodes=sum(r['module_nodes'] for r in results),
                  graphs_with_modules=sum(r['module_nodes'] > 0 for r in results),
                  isomorphism_pairs=len(isomorphisms), isomorphic_pairs=sum(1 for _, iso, _ in isomorphisms if iso),
                  largest_order=max((r['order'] for r in results), key=int),
                  dataset_sha256=digest(DATASET), example_executable_sha256=digest(binary),
                  engine_executable_sha256=digest(args.caylex))
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(report, indent=2)+'\n', encoding='utf-8')
    print(json.dumps(report, indent=2))


if __name__ == '__main__':
    main()
