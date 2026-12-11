"""Construct a graceful leaf extension. See README.md for the JSON format."""

import argparse
import json
import sys


def read_tree(edges, leaves, anchors=None):
    """Validate the tree and find four connected vertices with sufficient leaves."""
    m = len(leaves)
    if m < 4 or len(edges) != m - 1:
        raise ValueError("a core must have m >= 4 vertices and m-1 edges")
    if any(type(q) is not int or q < 0 for q in leaves):
        raise ValueError("leaf counts must be nonnegative integers")
    adj = [[] for _ in leaves]
    for a, b in edges:
        if type(a) is not int or type(b) is not int or not (0 <= a < m and 0 <= b < m):
            raise ValueError("core edge endpoint out of range")
        adj[a].append(b)
        adj[b].append(a)
    side = [-1] * m
    side[0] = 0
    queue = [0]
    for a in queue:
        for b in adj[a]:
            if side[b] == -1:
                side[b] = 1 - side[a]
                queue.append(b)
    if len(queue) != m:
        raise ValueError("the core is disconnected")
    if any(leaves[v] < len(adj[v]) - 1 for v in range(m)):
        raise ValueError("a leaf count is below the degree-minus-one minimum")
    if anchors is None:
        seen = [False] * m
        for v in range(m):
            if seen[v] or leaves[v] < 90 * m:
                continue
            queue = [v]
            seen[v] = True
            for a in queue:
                for b in adj[a]:
                    if not seen[b] and leaves[b] >= 90 * m:
                        queue.append(b)
                        seen[b] = True
                        if len(queue) == 4:
                            return adj, side, queue
        raise ValueError("no connected four-vertex anchor set exists")
    if len(anchors) != 4 or any(type(v) is not int or not 0 <= v < m for v in anchors):
        raise ValueError("anchors must name four core vertices")
    if len(set(anchors)) != 4 or any(leaves[v] < 90 * m for v in anchors):
        raise ValueError("anchors must be distinct and have at least 90m leaves each")
    if sum(b in anchors for a in anchors for b in adj[a]) != 6:
        raise ValueError("the four specified anchors must induce a connected subtree")
    return adj, side, anchors


def embed(adj, side, anchors, rem, M):
    """Sections 2 and 3 of the paper."""
    m = len(adj)
    odd = [v for v in range(m) if (len(adj[v]) - 1 + rem[v]) % 2]
    k_edges = [(a, b) for a in anchors for b in adj[a] if a < b and b in anchors]
    degrees = [0] * m
    for a, b in k_edges:
        degrees[a] += 1
        degrees[b] += 1
    central = next(((a, b) for a, b in k_edges if degrees[a] == degrees[b] == 2), None)
    forbidden = tuple(odd) if M % 2 and len(odd) == 2 else None
    special = central is not None and central == forbidden
    if central is not None and not special:
        edge = central
    else:
        edge = next(pair for pair in k_edges if pair != forbidden)
    u, v = edge if side[edge[0]] == 0 else edge[::-1]
    switch = next((a for a in odd if a != u and a != v), None)
    if special:
        unit = switch
    else:
        unit = next(a for a in anchors if a not in (u, v, switch)
                    and (u in adj[a] or v in adj[a]))
    parity = [0] * m
    parity[unit] = 1
    if switch is not None:
        fixed = sum((M * side[a] + parity[a]) % 2 for a in odd if a != switch)
        parity[switch] = (fixed + M * side[switch]) % 2
    assert parity[unit] == 1

    first = u if unit in adj[u] else v
    other = v if first == u else u
    parent = [-1] * m
    parent[u], parent[v] = u, v
    parent[unit] = first
    order = [first, other, unit]
    for a in order:
        for b in adj[a]:
            if parent[b] == -1:
                parent[b] = a
                order.append(b)

    c = [0] * m
    c[unit] = 1
    last = 1
    exceptional_sum = -1
    for b in order[3:]:
        p = parent[b]
        residue = 1 if parity[b] else 2
        x = last + 1 + (residue - last - 1) % 4
        if x == exceptional_sum:
            x += 4
        c[b] = last = x
        if parity[b] and c[p] % 2:
            exceptional_sum = x + c[p]
    return c, parent, u, v, unit


def construct(edges, leaves, anchors=None):
    """Return core labels and [core vertex, leaf label] pairs."""
    adj, side, anchors = read_tree(edges, leaves, anchors)
    m = len(leaves)
    rem = list(leaves)
    M = m + sum(rem) - 1
    c, parent, u, v, unit = embed(adj, side, anchors, rem, M)
    nonroots = [a for a in range(m) if a != u and a != v]
    core_labels = [M - c[a] if side[a] else c[a] for a in range(m)]
    out = []

    def put(owner, label):
        rem[owner] -= 1
        assert rem[owner] >= 0
        out.append((owner, label))

    # Outer boundary. Each coordinate records either a vertex or a nonroot sum.
    L = 1 + max(c[a] + c[parent[a]] for a in nonroots)
    R = M - L
    vertex_at = [-1] * L
    sum_at = [-1] * L
    for a in nonroots:
        p = parent[a]
        t = c[a] + c[p]
        vertex_at[c[a]] = a
        if p != u and p != v:
            sum_at[t] = a
        put(p, t if side[a] else M - t)
    pair_owner = u
    for y in range(1, L):
        a = vertex_at[y]
        b = sum_at[y]
        if a >= 0:
            if parent[a] not in (u, v):
                put(v if side[a] else u, y if side[a] else M - y)
        elif b >= 0:
            put(v if side[b] else u, M - y if side[b] else y)
        else:
            put(pair_owner, y)
            put(pair_owner, M - y)
            pair_owner = v if pair_owner == u else u

    # Closed cycles of signed coordinate moves.
    def emit_cycles(moves):
        nonlocal L, R
        width = 1 + max(src for src, _, _, _ in moves)
        assert 2 * width <= R - L + 1
        input_side = [-1] * width
        diff_side = [-1] * width
        for src, dst, a, positive in moves:
            inp = side[a] ^ positive
            assert input_side[src] == -1 and diff_side[dst] == -1
            input_side[src] = inp
            diff_side[dst] = positive
            put(a, R - src if inp else L + src)
        for y, inp in enumerate(input_side):
            if inp == -1:
                put(u, L + y)
                put(u, R - y)
            else:
                put(u if inp == diff_side[y] else v, L + y if inp else R - y)
        L += width
        R -= width

    # Traversing the dense weight table is linear and supplies descending order.
    by_weight = [-1] * (max(c) + 1)
    for a in nonroots:
        by_weight[c[a]] = a
    odd = [a for a in reversed(by_weight) if a >= 0 and rem[a] % 2]
    last = None
    if sum(c[a] for a in odd) % 2:
        last = next(a for a in odd if c[a] % 2)
        odd.remove(last)
    if len(odd) % 2 and unit in odd:
        odd.remove(unit)
    single = odd.pop() if len(odd) % 2 else None
    moves = []
    start = 0
    previous_low = None
    for i in range(0, len(odd), 2):
        a, b = odd[i:i + 2]
        if previous_low is not None and previous_low - c[a] == 1:
            emit_cycles(moves)
            moves = []
            start = 0
        top = start + c[a]
        end = top - c[b]
        moves.append((start, top, a, 1))
        moves.append((top, end, b, 0))
        moves.extend((y, y - 1, unit, 0) for y in range(end, start, -1))
        start = end + 1
        previous_low = c[b]
    if moves:
        emit_cycles(moves)
    if single is not None:
        weight = c[single]
        emit_cycles([(0, weight, single, 1)] +
                    [(y, y - 1, unit, 0) for y in range(weight, 0, -1)])

    # Staircases. The opposite root owns the gaps in each direction.
    for color, root in ((0, v), (1, u)):
        active = [(r, a) for r, a in enumerate(by_weight)
                  if a >= 0 and side[a] == color and rem[a] >= 2]
        if not active:
            continue
        limit = active[-1][0]
        prefix = 0
        previous_weight = 0
        same, opposite = (L, R) if color == 0 else (R, L)
        direction = 1 if color == 0 else -1
        for r, a in active:
            for j in range(previous_weight, r):
                put(root, same + direction * (prefix + j))
            count = rem[a] // 2
            for j in range(prefix, prefix + count):
                put(a, same + direction * (j + r))
                put(a, opposite - direction * j)
            prefix += count
            previous_weight = r
        for y in range(prefix, prefix + limit):
            put(root, opposite - direction * y)
        width = prefix + limit
        assert 2 * width <= R - L + 1
        L += width
        R -= width

    length = R - L + 1
    skip = -1
    if last is None:
        if length % 2:
            put(u if rem[u] % 2 else v, L + length // 2)
    else:
        w = c[last]
        assert length % 2 == 0 and w % 2 == 1 and length > w
        y = (length - 1 + w) // 2 if side[last] == 0 else (length - 1 - w) // 2
        z = length - 1 - y
        put(last, L + y)
        put(v if side[last] == 0 else u, L + z)
        skip = min(y, z)
    assert rem[u] % 2 == rem[v] % 2 == 0
    for y in range(length // 2):
        if y != skip:
            root = u if rem[u] else v
            put(root, L + y)
            put(root, R - y)
    assert not any(rem)
    return {"core_labels": core_labels, "leaves": out}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("instance", help="JSON file with edges, leaf_counts, and optional anchors")
    args = parser.parse_args()
    with open(args.instance, encoding="utf-8") as source:
        instance = json.load(source)
    answer = construct(instance["edges"], instance["leaf_counts"], instance.get("anchors"))
    json.dump(answer, sys.stdout, separators=(",", ":"))
    sys.stdout.write("\n")


if __name__ == "__main__":
    main()
