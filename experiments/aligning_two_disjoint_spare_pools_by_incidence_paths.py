"""Recover complete real rectangles after translating two disjoint spare pools.

Only the offset and the endpoint columns are returned. No exact matching
oracle used here. A refused chart does not decide feasibility.
"""
from functools import reduce
from itertools import combinations, product
from operator import xor, or_

from reading_two_capacity_tests_on_the_same_hidden_slots import (
    bits, check_graph, realize, solver, spare)


def take(vectors, mask):
    return reduce(xor, (vectors[i.bit_length()-1] for i in bits(mask)), 0)


def normalize(M):
    """Give each pool its own origin. No reference vertex is shared."""
    S = [spare(X) for X in M]
    if not S or any(len(X) < 3 for X in S):
        return
    key = [frozenset(x ^ y for x, y in combinations(A, 2)) for A in S]
    keys = list(dict.fromkeys(key))
    if len(keys) != 2:
        return
    color = [keys.index(k) for k in key]
    B = []
    for j in (0, 1):
        A = S[color.index(j)]
        B.append({x ^ min(A) for x in A})
    offsets = []
    for A, j in zip(S, color):
        origins = [x for x in A if {x ^ v for v in A} == B[j]]
        if len(origins) != 1:
            return
        offsets.extend(origins)
    T = [{x ^ w for x in X - S0} for X, S0, w in zip(M, S, offsets)]
    if not all(T):
        return
    return color, B, offsets, T


def path_vectors(cols, other):
    """Include only paths with both endpoints visible in the common span."""
    drawing = realize(cols)
    if drawing is None:
        return []
    image, E = drawing
    U = sorted(cols)
    inv = solver([E[x] for x in U])[0]
    common = [take(U, j & ((1 << len(U))-1)) for j in solver(U+sorted(other))[1]]
    ports = reduce(or_, map(image, common), 0)
    result = set()
    for v, w in combinations(bits(ports), 2):
        path = inv(v ^ w)
        if path is not None and path.bit_count() % 2:
            result.add(take(U, path))
    return sorted(result)


def trials(A, B, short=True):
    yield "graphic", 0
    if short:
        for p in sorted({a ^ b for a, b in product(A, B)}):
            yield "pair", p
    for p in sorted({a ^ b for a, b in product(path_vectors(A, B), path_vectors(B, A))}):
        yield "path", p


def acquire_chart(menus, log=None, short=True):
    """Return an exact certificate for all targets, or None."""
    M = [set(X) for X in menus]
    parts = normalize(M)
    if parts is None:
        return
    color, B, offsets, T = parts
    real = [sorted(set().union(*(Y for Y, c in zip(T, color) if c == j)))
            for j in (0, 1)]
    C = [sorted(A - {0}) for A in B]
    vectors = real + C
    masks = []
    allcols = []
    for Y in vectors:
        masks.append(((1 << len(Y))-1) << len(allcols))
        allcols.extend(Y)
    pre, deps = solver(allcols)
    if any(d & (masks[2] | masks[3]) or any((d & m).bit_count() % 2
           for m in masks[:2]) for d in deps):
        return
    seen = set()
    for kind, p in trials(*real, short=short):
        if p in seen:
            continue
        seen.add(p)
        if p:
            k = pre(p)
            if (k is None or k & (masks[2] | masks[3])
                    or any(not (k & m).bit_count() % 2 for m in masks[:2])):
                continue

        def project(x):
            return min(x, x ^ p)

        R = [{project(x) for x in Y} for Y in T]
        if any(0 in Y or len(Y) != len(X) for X, Y in zip(T, R)):
            continue
        data = realize(set().union(*R))
        if data is None:
            continue
        image, edges = data
        Z = check_graph(R, edges)
        if not Z:
            continue
        if log is not None:
            log.append((kind, len(seen), p))
        real_maps = [{edges[project(x)]: x ^ w for x in X} for X, w in zip(T, offsets)]

        def target(y):
            u = reduce(xor, offsets, y)
            b = pre(u)
            if b is None:
                return
            par = [(b & m).bit_count() % 2 for m in masks[:2]]
            J = []
            for j in (0, 1):
                need = [allcols[i.bit_length()-1] for i in bits(b & masks[j+2])]
                u = reduce(xor, need, u)
                need += [0]*((color.count(j) - len(need) - par[j]) % 2)
                J.append(need)
            return image(project(u)), J

        return color, Z, real_maps, offsets, B, target


def decode(chart, y, used):
    """used maps each real slot to its incident pair in the drawing."""
    color, _, back, offsets, B, target = chart
    demand, requirements = target(y)
    assert reduce(xor, used.values(), 0) == demand
    ans = [None]*len(color)
    for i, pair in used.items():
        ans[i] = back[i][pair]
    for j, J in enumerate(requirements):
        idle = [i for i, c in enumerate(color) if j == c and i not in used]
        assert len(idle) >= len(J) and (len(idle)-len(J)) % 2 == 0
        for i, x in zip(idle, J + [0]*(len(idle)-len(J))):
            ans[i] = offsets[i] ^ x
    assert reduce(xor, ans, 0) == y
    return ans
