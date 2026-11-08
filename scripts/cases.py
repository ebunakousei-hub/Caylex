"""Reproducible inputs shared by the GAP checker and performance comparison."""
import random
import json
from pathlib import Path


def identity(n):
    return list(range(n))


def cycle(n, points=None):
    p = identity(n)
    points = list(range(n)) if points is None else list(points)
    for i, x in enumerate(points):
        p[x] = points[(i + 1) % len(points)]
    return p


def compose(p, q):
    return [q[x] for x in p]


def inverse(p):
    q = identity(len(p))
    for i, x in enumerate(p):
        q[x] = i
    return q


def symmetric(n):
    return [cycle(n), cycle(n, [0, 1])]


def product_symmetric(blocks, width):
    generators = []
    for block in range(blocks):
        for g in symmetric(width):
            p = identity(blocks * width)
            p[block * width:(block + 1) * width] = [block * width + x for x in g]
            generators.append(p)
    return generators


def benchmark_cases():
    return json.loads((Path(__file__).resolve().parents[1] / "datasets" / "benchmark_groups.json").read_text(encoding="utf-8"))


def group_cases(seed, count):
    rng = random.Random(seed)
    cases = benchmark_cases() + [
        dict(name="empty", degree=0, generators=[]),
        dict(name="trivial", degree=10, generators=[]),
        dict(name="S4", degree=4, generators=symmetric(4)),
        dict(name="S40", degree=40, generators=symmetric(40)),
        dict(name="C3xC4", degree=7, generators=[cycle(7, range(3)), cycle(7, range(3, 7))]),
    ]
    for i in range(count):
        n = rng.randrange(1, 19)
        generators = [rng.sample(range(n), n) for _ in range(rng.randrange(5))]
        cases.append(dict(name=f"random-{i}", degree=n, generators=generators))
    for i, case in enumerate(cases):
        n = case["degree"]
        generators = case["generators"]
        query = identity(n)
        for _ in range(12):
            if generators:
                query = compose(query, rng.choice(generators))
        case["queries"] = [identity(n), query] + [rng.sample(range(n), n) for _ in range(6)]
        case["stabilizer_points"] = sorted(set([0, n // 2, n - 1])) if n else []
        case["verify"] = True
        if i % 3 == 1:
            case["transversal_cache_bytes"] = 0
        elif i % 3 == 2:
            case["transversal_cache_bytes"] = 8192
    return cases


def permutation_cases(seed, count):
    rng = random.Random(seed ^ 0xBEEF)
    return [dict(left=rng.sample(range(n), n), right=rng.sample(range(n), n),
                 exponent=rng.choice([0, 1, -1, 5, -17, -(1 << 63), (1 << 63) - 1]))
            for n in [rng.randrange(41) for _ in range(count)]]


def graph_cases(seed, count):
    rng = random.Random(seed ^ 0xFACE)
    cases = [
        dict(name="empty-domain", degree=0, edges=[]),
        dict(name="edgeless-8", degree=8, edges=[]),
        dict(name="cycle-12", degree=12, edges=[[i, (i + 1) % 12] for i in range(12)]),
        dict(name="complete-8", degree=8, edges=[[a, b] for a in range(8) for b in range(a + 1, 8)]),
        dict(name="two-triangles", degree=6, edges=[[0, 1], [1, 2], [2, 0], [3, 4], [4, 5], [5, 3]]),
        dict(name="petersen", degree=10, edges=[[i, (i + 1) % 5] for i in range(5)]
             + [[i + 5, (i + 2) % 5 + 5] for i in range(5)] + [[i, i + 5] for i in range(5)]),
    ]
    for i in range(count):
        n = rng.randrange(1, 13)
        cases.append(dict(name=f"random-graph-{i}", degree=n,
                          colors=[rng.randrange(3) for _ in range(n)],
                          edges=[[a, b] for a in range(n) for b in range(a + 1, n) if rng.random() < 0.35]))
    return cases
