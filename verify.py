"""Verify a leaf-extension certificate directly against the graceful definition."""

import argparse
import json


def verify(edges, leaf_counts, certificate):
    m = len(leaf_counts)
    if m == 0 or len(edges) != m - 1:
        raise ValueError("core edge count")
    if any(type(n) is not int or n < 0 for n in leaf_counts):
        raise ValueError("leaf counts")
    adj = [[] for _ in range(m)]
    for a, b in edges:
        if any(type(v) is not int or not 0 <= v < m for v in (a, b)) or a == b:
            raise ValueError("core edge endpoints")
        adj[a].append(b)
        adj[b].append(a)
    seen = bytearray(m)
    seen[0] = 1
    queue = [0]
    for a in queue:
        for b in adj[a]:
            if not seen[b]:
                seen[b] = 1
                queue.append(b)
    if len(queue) != m:
        raise ValueError("core connectivity")
    N = m + sum(leaf_counts)
    f = certificate["core_labels"]
    leaves = certificate["leaves"]
    if len(f) != m or len(leaves) != N - m:
        raise ValueError("certificate size")
    labels = bytearray(N)
    differences = bytearray(N)
    counts = [0] * m

    def record(bitmap, x, minimum, description):
        if type(x) is not int or not minimum <= x < N or bitmap[x]:
            raise ValueError(f"invalid or repeated {description} {x!r}")
        bitmap[x] = 1

    for x in f:
        record(labels, x, 0, "vertex label")
    for a, b in edges:
        record(differences, abs(f[a] - f[b]), 1, "edge difference")
    for p, x in leaves:
        if type(p) is not int or not 0 <= p < m:
            raise ValueError("leaf parent")
        record(labels, x, 0, "vertex label")
        record(differences, abs(f[p] - x), 1, "edge difference")
        counts[p] += 1
    if counts != list(leaf_counts):
        raise ValueError("leaf multiplicities disagree with the instance")
    if not all(labels) or differences[0] or differences.count(1) != N - 1:
        raise ValueError("label or difference spectrum is incomplete")
    return N


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("instance")
    parser.add_argument("certificate")
    args = parser.parse_args()
    try:
        with open(args.instance, encoding="utf-8-sig") as source:
            instance = json.load(source)
        with open(args.certificate, encoding="utf-8-sig") as source:
            certificate = json.load(source)
        N = verify(instance["edges"], instance["leaf_counts"], certificate)
    except (KeyError, TypeError, ValueError) as failure:
        parser.exit(1, f"Invalid certificate or instance: {failure}\n")
    print(f"Verified graceful labeling on {N} vertices.")


if __name__ == "__main__":
    main()
