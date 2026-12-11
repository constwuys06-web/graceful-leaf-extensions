"""Definition-based checks for the constructor, run with python -B test_reproduce.py."""

import argparse
from copy import deepcopy
from heapq import heapify, heappop, heappush
from itertools import product
import random

from construct import construct
from verify import verify


def prufer(code):
    m = len(code) + 2
    degrees = [1] * m
    for a in code:
        degrees[a] += 1
    ends = [v for v, degree in enumerate(degrees) if degree == 1]
    heapify(ends)
    edges = []
    for a in code:
        b = heappop(ends)
        edges.append((a, b))
        degrees[a] -= 1
        if degrees[a] == 1:
            heappush(ends, a)
    return edges + [(heappop(ends), heappop(ends))]


def instance(edges, parity, rng=None):
    m = len(edges) + 1
    adj = [[] for _ in range(m)]
    for a, b in edges:
        adj[a].append(b)
        adj[b].append(a)
    k = [0]
    for a in k:
        for b in adj[a]:
            if b not in k and len(k) < 4:
                k.append(b)
        if len(k) == 4:
            break
    leaves = [len(adj[v]) - 1 for v in range(m)]
    for i, v in enumerate(k):
        leaves[v] = 90 * m + (parity >> i & 1)
    if rng is not None:
        for v in range(m):
            leaves[v] += rng.randrange(24) if rng.randrange(3) == 0 else 0
    return leaves, k


def check(edges, leaves, anchors):
    cert = construct(edges, leaves, anchors)
    verify(edges, leaves, cert)
    return cert


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--exhaustive-six", action="store_true")
    args = parser.parse_args()
    checked = 0
    for m in range(4, 7 if args.exhaustive_six else 6):
        for code in product(range(m), repeat=m - 2):
            edges = prufer(code)
            for parity in range(16):
                leaves, anchors = instance(edges, parity)
                check(edges, leaves, anchors if parity % 2 else None)
                checked += 1
    print(f"Exhaustive labeled cores and 16 anchor parities: {checked}")

    rng = random.Random(20261211)
    for _ in range(200):
        m = rng.randint(4, 150)
        edges = prufer([rng.randrange(m) for _ in range(m - 2)])
        rng.shuffle(edges)
        leaves, anchors = instance(edges, rng.randrange(16), rng)
        check(edges, leaves, anchors)
    print("Seeded random cases with exterior surplus: 200")
    for m in (4, 7, 100, 1000):
        for shape in ([(i, i + 1) for i in range(m - 1)], [(0, i) for i in range(1, m)]):
            for parity in (0, 5, 15):
                leaves, k = instance(shape, parity)
                check(shape, leaves, k)
    print("Paths and stars through core order 1000: 24")

    # This path forces the forbidden-middle-edge case with the first four anchors.
    edges = [(0, 1), (1, 2), (2, 3)]
    leaves = [360] * 4
    cert = check(edges, leaves, [0, 1, 2, 3])
    for change in ("label", "parent", "difference"):
        invalid = deepcopy(cert)
        if change == "label":
            invalid["core_labels"][0] = invalid["core_labels"][1]
        elif change == "parent":
            p, x = invalid["leaves"][0]
            invalid["leaves"][0] = ((p + 1) % 4, x)
        else:
            pos = next(i for i, (p, _) in enumerate(invalid["leaves"]) if p != invalid["leaves"][0][0])
            p, x = invalid["leaves"][0]
            q, y = invalid["leaves"][pos]
            invalid["leaves"][0], invalid["leaves"][pos] = (p, y), (q, x)
        try:
            verify(edges, leaves, invalid)
        except ValueError:
            continue
        raise AssertionError(f"verifier accepted corrupted {change}")
    print("Forced path case and three corrupted-certificate checks: passed")


if __name__ == "__main__":
    main()
