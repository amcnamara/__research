"""Signed exact-one gates wired through planted matching cores at girth eight.

Run with Python 3 and the z3-solver dependency of the old input reader.
The counts and the cut certificates in this file do not use a solver.
"""
from itertools import product
from random import Random

from testing_unique_matching_extensions_at_girth_eight_and_ten import (
    SOCKETS, covers, girth, graph, planted_rows,
)


def compile_gate(seed, separate=False, tied=False):
    # ¬x + g + s = ¬y + g + t = s + t + u = 1. Names 0...5.
    # With tied=True, y=1-x is enforced by deleting a vertex on each side.
    source = [(0, 2, 3), (1, 2, 4), (3, 4, 5)]
    groups = [[(i, j) for j, row in enumerate(source) if i in row] for i in range(6)]
    if tied:
        groups[0].extend(groups.pop(1))
    m = len(groups)
    core = planted_rows(SOCKETS[8])
    assert covers(sum(core, []), 36) == 1
    rng = Random(seed)
    # Links form a bijection in each colour. Compare a core per variable.
    links = []
    for c in range(3):
        if separate:
            perm = list(range(6))
            rng.shuffle(perm)
            pool = [36*i+10+6*c+j for i in range(m) for j in perm]
        else:
            pool = [36*i+10+6*c+j for i in range(m) for j in range(6)]
            rng.shuffle(pool)
        links.append(iter(pool))

    # Codes are constants 0/1 or signed copies ±(2+i).
    codes = ([1]*10 + [0]*26)*m
    layers = [[tuple(36*i+x for x in row) for i in range(m) for row in L]
              for L in core]
    ports = {}
    for group in groups:
        i = group[0][0]
        n = 6+len(group)
        value = -(i+2) if i < 2 else i+2
        assert len(group) in (1, 2)
        holes = {("left" if e == (1, 1) and tied else "right", 4*j): e
                 for j, e in enumerate(group)}

        def shore(name, label):
            vertices = {}
            for v in range(n):
                if (name, v) not in holes:
                    vertices[v] = len(codes)
                    codes.append(label)
            return vertices

        A, B = shore("left", value), shore("right", -value)
        for c, step in enumerate((0, 1, 3)):
            for right in range(n):
                left = (right-step) % n
                if right not in B:
                    ports[holes["right", right], c] = A[left]
                elif left not in A:
                    ports[holes["left", left], c] = B[right]
                else:
                    layers[c].append((A[left], B[right], next(links[c])))
    for c, layer in enumerate(layers):
        layer.extend(tuple(ports[(i, j), c] for i in row) for j, row in enumerate(source))
        assert sorted(v for r in layer for v in r) == list(range(len(codes)))
    return codes, sum(layers, [])


def check_words(codes, rows, tied):
    counts = {}
    for bits in product((0, 1), repeat=6):
        x, y, g, s, t, u = bits
        if tied and y != 1-x:
            continue
        word = [z if z in (0, 1) else bits[abs(z)-2] ^ (z < 0) for z in codes]
        for row in rows:
            if all(abs(codes[i]) >= 2 for i in row):
                continue
            assert sum(word[i] for i in row) == 1
        passes = all(sum(word[i] for i in row) == 1 for row in rows)
        assert passes == (g == x*y and s == x-g and t == y-g and u == 1-s-t)
        if passes:
            assert (x, y) not in counts
            counts[x, y] = g
    assert len(counts) == (2 if tied else 4) and sum(counts.values()) == int(not tied)
    # Independent exact cover enumeration, including a request at a real output.
    assert covers(rows, len(codes)) == len(counts)
    assert covers(rows+[(codes.index(4),)], len(codes)) == sum(counts.values())
    return counts


def paths(adj, u, v, size):
    """Induced minimum degree two on u's side makes both continuations necessary."""
    a, b = sorted(set(adj[u])-{v})
    paths = [(a, u, b)]
    for _ in range(size-3):
        paths = [path+(w,) for path in paths for w in adj[path[-1]] if w not in path]
    return paths


def separated(adj, A, B, goal):
    """Construct goal unit flows from A to B, allowing shared terminal vertices."""
    if not set(A).isdisjoint(B):
        return True
    # Saturated arcs are omitted. Using a reverse arc cancels existing flow.
    used = set()
    for _ in range(goal):
        prev = dict.fromkeys(A)
        queue = list(A)
        end = None
        for x in queue:
            for y in adj[x]:
                if y in prev or (x, y) in used:
                    continue
                prev[y] = x
                if y in B:
                    end = y
                    break
                queue.append(y)
            if end is not None:
                break
        if end is None:
            side = set(prev)
            assert sum(len(set(adj[x])-side) for x in side) < goal
            return False
        while prev[end] is not None:
            x = prev[end]
            if (end, x) in used:
                used.remove((end, x))
            else:
                used.add((x, end))
            end = x
    return True


def check_cyclic(adj, g):
    assert all(len(row) == 3 for row in adj)
    assert girth(adj) == g
    reached = {0}
    queue = [0]
    for v in queue:
        for w in adj[v]:
            if w not in reached:
                reached.add(w)
                queue.append(w)
    assert len(reached) == len(adj) > 2*g
    # A minimum cut with cycles on both sides has minimum induced degree
    # two on each side. Otherwise move the leaf and keep both cycles.
    checks = 0
    for u, N in enumerate(adj):
        for v in sorted(N):
            if u < v:
                for A, B in product(paths(adj, u, v, g-2), paths(adj, v, u, g-2)):
                    checks += 1
                    if not separated(adj, A, B, g):
                        raise AssertionError((checks, u, v, A, B))
    return checks


def compare(tied):
    seed = 1 if tied else 10
    for separate in (True, False):
        codes, rows = compile_gate(26 if separate else seed, separate, tied)
        adj = graph(len(codes), rows)
        assert girth(adj) == 8
        counts = check_words(codes, rows, tied)
        print(f"tied={tied}, separate={separate}, {len(codes)} bits, {counts}", flush=True)
        if separate:
            # The last variable u still has only one occurrence. Its core,
            # scaffold and internal rows form a side with a three-edge cut.
            top = 36*(5 if tied else 6)
            U = set(range(top-36, top)) | set(range(len(codes)-13, len(codes)))
            inside = U | {j for j, row in enumerate(rows, len(codes)) if set(row) <= U}
            assert len(inside) == 97 and sum(len(adj[j]-inside) for j in inside) == 3
            assert len(adj)-len(inside) > 3
            print("cyclic cut 3 at u")
        else:
            print("certified path pairs", check_cyclic(adj, 8))


if __name__ == "__main__":
    # The first unfiltered shuffle keeps the answers but has a short cycle.
    labels, bad = compile_gate(1)
    assert girth(graph(len(labels), bad)) == 6
    assert check_words(labels, bad, False)[1, 1] == 1
    compare(True)
    compare(False)
