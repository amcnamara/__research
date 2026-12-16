"""Reproduce the one-way signed copy and audit the competing tests."""

from collections import Counter
from itertools import combinations, product
from math import isqrt
from random import Random

import networkx as nx
from choosing_a_pair_without_finding_a_propagation_witness import (
    affine_rows,
    choose,
    parity,
    pivots,
    recover_from_witness,
    reduce_bit,
    restrict,
)
from choosing_a_safe_pair_by_copying_part_of_the_actual_clauses import (
    certified,
    copy_rule,
    decoded,
)


def parse(text):
    return tuple(tuple(map(int, e.split(","))) for e in text.split())


XOR = parse("""
31,103,118 4,49,121 57,62,99 12,45,128 33,37,63 69,101,123
39,47,124 36,52,86 41,48,81 71,73,114 16,64,83 42,50,96
6,60,125 44,55,100 9,54,108 77,88,113 14,87,110 18,35,102
38,72,84 22,117,126 74,85,106 26,28,91 68,76,79 82,95,97
24,98,127 107,119,120 5,104,105 53,56,70 19,111,112 10,27,115
25,78,89 7,29,58 3,21,43 20,67,75 15,30,122 1,40,92
2,34,109 23,59,66 13,65,93 8,61,90 51,80,116 11,32,94
7,17,46 62,76,118 37,43,128 10,82,90 9,22,112 2,18,101
52,57,117 36,42,67 53,59,83 50,93,100 5,44,63 8,30,54
56,98,103 84,123,124 1,6,87 32,92,114 16,80,110 25,126,127
39,78,119 4,75,99 11,45,89 41,91,109 31,85,88 13,97,113
14,46,106 55,71,121 19,28,125 70,95,104 27,33,58 64,79,122
20,35,116 21,65,72 38,73,115 48,51,69 68,77,107 3,66,102
15,47,74 23,26,40 24,111,120 17,94,108 12,60,96 49,61,69
29,34,104 71,86,105 7,8,81 18,115,118 37,48,70 24,50,102
34,119,128 19,32,74 26,79,96 3,81,126 58,68,84 6,43,73
13,49,110 64,72,117 33,78,93 30,59,109 12,52,80 54,86,103
99,122,125 20,25,31 29,75,87 45,76,121 39,82,98 106,107,116
9,53,88 51,65,112 28,63,123 105,113,127
""")
MASK = parse("""
-40,55,120 -22,44,60 -95,101,108 -83,94,100 -10,66,89 17,-23,38
-11,-91,97 -16,-90,111 -47,-61,77 14,-41,-62 -67,92,-124 36,-46,-89
21,-42,-85 35,40,-57 95,-107,114 -15,22,27 46,-56,-60 56,57,-123
-38,-44,-97 41,67,-111 15,-45,-101 83,106,-115 -27,86,91 10,-48,-55
-14,39,71 -25,-96,-108 61,62,-94 -8,12,-114 11,-21,-120 -92,113,122
-43,-100,124 -29,47,-66 23,-51,98 -63,85,90 -19,-35,105 8,-18,78
42,-59,121 -80,-84,-109 -34,79,112 -72,-87,-103 50,-77,-117 38,-99,119
43,-54,-116 -70,-102,-110 -6,-24,76 -7,28,121 13,-74,-81 -31,48,-125
""")


def representation(n, eqs):
    B = pivots(eqs)
    assert 0 not in B
    return [0] + [reduce_bit(B, 1 << i) for i in range(1, n + 1)]


def spans(vecs):
    Y = {0}
    for v in vecs:
        Y.update([x ^ v for x in Y])
    return Y


def assignments(columns):
    """Truth tables in free-variable order. Column bit 0 is the constant."""
    free = sorted({v for v in columns if v >= 2 and v.bit_count() == 1})
    M = 1 << len(free)
    mask = (1 << M) - 1
    inputs = {
        h: (mask // (1 + (1 << (1 << j)))) << (1 << j) for j, h in enumerate(free)
    }
    values = []
    for c in columns:
        b = mask if c & 1 else 0
        for h, x in inputs.items():
            if c & h:
                b ^= x
        values.append(b)
    return mask, values


def template_tests():
    P = nx.Graph()
    B = nx.Graph()
    for j, e in enumerate(XOR + MASK):
        u = tuple(map(abs, e))
        assert len(set(u)) == 3 and min(u) > 0 and max(u) <= 128
        B.add_edges_from((-j - 1, i) for i in u)
        if j < len(XOR):
            P.add_edges_from(combinations(u, 2))
    assert nx.girth(B) == 10
    assert (
        min(nx.shortest_path_length(B, i, j) for i, j in combinations(range(1, 6), 2))
        >= 6
    )
    assert nx.node_connectivity(P) >= 4
    assert nx.is_connected(P.subgraph(range(5, 129)))
    deg = Counter(i for e in XOR for i in e)
    assert min(deg.values()) == 2 and max(deg.values()) == 3
    print(
        "graph", len(P), len(XOR), len(MASK), [deg[i] for i in range(1, 6)], flush=True
    )
    R = [sum(1 << j for j in row) for row in XOR]
    assert all(min(map(abs, row)) > 5 for row in MASK)
    assert len(pivots(R)) == 112
    C = representation(128, R)
    assert len(set(C)) == 129
    for k in (0, 4, 5):
        D = R + [1 << i for i in range(1, k + 1)]
        assert len(pivots(D)) == 112 + k
        c = representation(128, D)
        mask, V = assignments(c)
        s = mask
        report = []
        for j, t in enumerate(MASK, 1):
            allowed = 0
            for u in t:
                allowed |= V[abs(u)] ^ (mask if u < 0 else 0)
            s &= allowed
            if j in (27, 28, 47, 48):
                available = pivots(i for i in range(mask.bit_length()) if (s >> i) & 1)
                report.append((j, s.bit_count(), len(available)))
                if j == 48:
                    assert s == 1
                if k == 5 and j in (27, 28):
                    assert len(available) == 11 and all(b & s for b in V[6:])
        print("truth", k, report, flush=True)
    assert all(c[6:])
    L = [spans(c[abs(i)] for i in e) for e in MASK]
    assert all(len(y) == 8 for y in L)
    assert all(len(y & z) <= 2 for y, z in combinations(L, 2))
    census = Counter()
    for k in (0, 1, 2):
        for sites in combinations(range(6, 129), k):
            T = spans(c[j] for j in sites)
            tight = [y for y in L if len(y & T) > 2]
            assert len(tight) <= 1
            if tight:
                assert T <= (U := tight[0])
                assert all(len(y & U) <= 2 for y in L if y != U)
            W = tight[0] if tight else T
            # Even combining two residual mask clauses cannot cover half
            # of the affine space. The rank-two directions must be distinct.
            planes = [
                frozenset(min(y ^ v for v in W) for y in Y)
                for Y in L
                if len(Y & W) == 2
            ]
            assert all(len(Z) == 4 for Z in planes) and len(planes) == len(set(planes))
            census[k, len(T), len(tight)] += 1
    print("private", sorted(census.items()), flush=True)


def instance(masks=(28, 27), G=(), m=0, flip=0):
    """Each master and sender has a private unconstrained parity block.
    All hidden constants use all 48 masks. History uses two key blocks.
    """
    end = 4
    Q = []
    labels = []

    def block(cut):
        nonlocal end
        loc = tuple(range(5)) + tuple(range(end + 1, end + 125))
        end += 124
        labels.append(loc)
        for e in XOR:
            Q.extend(parity(tuple(loc[i] for i in e), 0))
        Q.extend(
            tuple(loc[abs(i)] * (1 if i > 0 else -1) for i in t) for t in MASK[:cut]
        )
        return loc[5]

    a, b = map(block, masks)
    T = [block(0) for _ in range(m)]
    for clause in G:
        assert len(clause) == len(set(map(abs, clause))) == 3
        out = []
        for x in clause:
            i = T[abs(x) - 1]
            y = block(0)
            z = block(0)
            for r in ((i, y, block(48)), (y, z, block(48))):
                Q.extend(parity(r, 0))
            out.append(z if x > 0 else -z)
        Q.append(tuple(out))
    s = isqrt((max(end, len(Q)) - 1) // 2) + 1
    H = 2 * s * s
    L = [(-i, k) for i in range(end + 1, H + 1) for k in (a, b)] + [(-a, -b)]

    def literal(x):
        return -x if flip ^ (abs(x) == b) else x

    return H, end, [tuple(map(literal, r)) for r in Q], L, labels, T


def renaming(H, Q, L, seed):
    r = Random(seed)
    n = list(range(1, H + 1))
    r.shuffle(n)
    d = [0] + [j * r.choice([-1, 1]) for j in n]

    def row(t):
        u = [d[abs(p)] * (1 if p > 0 else -1) for p in t]
        r.shuffle(u)
        return tuple(u)

    F = list(map(row, Q))
    r.shuffle(F)
    return F, list(map(row, L)), d


def run(data, seed):
    H, n, Q, L, labels, _ = data
    F, A, R = renaming(H, Q, L, seed)
    U = [abs(i) for i in R[1 : n + 1]]
    skip = frozenset(map(abs, A[-1]))
    sites = set(U)

    def eligible(e):
        i, j = e
        return i < j and i in sites and j in sites and frozenset(e) != skip

    if n < 1000:
        pairs = [e for e in combinations(sorted(U), 2) if eligible(e)]
        assert choose(F + A, pairs) is None
        move, theta = copy_rule(F, A, pairs)
    else:
        # Give membership in the entire active clique minus the two keys.
        move, theta = copy_rule(F, A, eligible)
    assert certified(F + A, move, theta)
    i, j, x, y = move
    a, b = (abs(R[t[5]]) for t in labels[:2])
    assert not {a, b} & {i, j}
    U, V = labels[:2]
    assert any(
        {abs(R[z]), abs(R[q])} == {i, j} for z, q in zip(U[6:], V[6:], strict=True)
    )
    H0 = [
        (abs(p) - 1, abs(q) - 1, int(p < 0), int(q < 0))
        if abs(p) < abs(q)
        else (abs(q) - 1, abs(p) - 1, int(q < 0), int(p < 0))
        for p, q in A
    ]
    assert decoded(F, H0, lambda p: eligible((p[0] + 1, p[1] + 1))) == (
        i - 1,
        j - 1,
        x,
        y,
    )
    return F, A, R, move, theta


def test_alive(data, seed):
    H, _n, Q, L, labels, _ = data
    F, A, R, move, theta = run(data, seed)
    i, j, x, y = move
    counts = []
    for S, sz in zip(labels, (28, 27), strict=True):
        diff = next(k for k in range(6, 129) if abs(R[S[k]]) in (i, j))
        c = representation(
            128, [sum(1 << p for p in r) for r in XOR] + [1 << t for t in range(1, 6)]
        )
        mask, V = assignments(c)
        W = mask
        for r in MASK[:sz]:
            val = 0
            for u in r:
                val |= V[abs(u)] ^ (mask if u < 0 else 0)
            W &= val
        rows = {}
        for t in range(1 << 11):
            if (W >> t) & 1:
                rows[(V[diff] >> t) & 1] = {
                    S[k]: (V[k] >> t) & 1 for k in range(1, 129)
                }
        assert len(rows) == 2
        counts.append(list(rows.values()))
    hits = set()
    outputs = set()
    for w1, w2 in product(*counts):
        w = dict.fromkeys(range(1, H + 1), 0) | w1 | w2
        w[labels[1][5]] = 1
        assert not restrict(Q + L, w)
        X = {abs(R[u]): v ^ (R[u] < 0) for u, v in w.items()}
        assert not restrict(F + A, X)
        Y = {k: X.get(t, 0) ^ s for k in X for t, s in [theta.get(k, (k, 0))]}
        assert not restrict(F + A, Y)
        assert (Y[i], Y[j]) != (x, y)
        hits.add((X[i], X[j]))
        outputs.add((Y[i], Y[j]))
    assert len(hits) == 4 and len(outputs) == 2
    return move


def affine_trials(data):
    """Independent closure scan. Each blocked affine point can only yield
    a new equation when its projection has at most two points.
    """
    H, n, Q, _L, labels, _ = data
    a, b = (iv[5] for iv in labels)
    c = representation(n, affine_rows(Q))
    singles = [
        t for t in Q if sum(set(map(abs, t)) == set(map(abs, u)) for u in Q) == 1
    ]
    singles.append((-a, -b))
    constraints = []
    for row in singles:
        E = [c[abs(i)] ^ (i < 0) for i in row]
        constraints.append(E)
    # Cache by the homogeneous span of the input pins. A fresh zero or
    # one-dimensional row can first appear only at span intersection.
    spansets = [spans(i >> 1 for i in e) for e in constraints]
    assert all(
        len(S) == 1 << len(e) for S, e in zip(spansets, constraints, strict=True)
    )
    look = {}
    for idx, S in enumerate(spansets):
        for v in S - {0}:
            look.setdefault(v, set()).add(idx)

    def add(B, x):
        v = reduce_bit(B, x)
        assert v != 1
        if v:
            B[v.bit_length() - 1] = v
            return True
        return False

    def close(B):
        while True:
            V = spans(v >> 1 for v in B.values())
            relevant = set().union(*(look[x] for x in V if x in look))
            for r in relevant:
                e = constraints[r]
                L = {j for x in e if (j := reduce_bit(B, x))}
                if 1 in L or any(j ^ 1 in L for j in L):
                    continue
                assert L
                if len(L) == 1 and add(B, next(iter(L)) ^ 1):
                    break
            else:
                return len(B)

    ct = Counter()
    for i, j in combinations(range(1, n + 1), 2):
        if {i, j} == {a, b}:
            continue
        for x, y in product((0, 1), repeat=2):
            B = pivots([c[i] ^ x, c[j] ^ y])
            assert len(B) == 2 and 0 not in B
            ct[close(B)] += 1
    print("closure", n, H, len(singles), sorted(ct.items()), flush=True)


def locked(flip):
    data = instance((48, 48), flip=flip)
    H, n, Q, L, labels, _ = data
    a, b = (z[5] for z in labels)
    w = dict.fromkeys(range(1, H + 1), 0)
    for i in range(1, n + 1):
        w[i] = flip ^ (i == b)
    assert not restrict(Q + L, w)
    v = a if flip else b
    e = next(r for r in Q if v in map(abs, r))
    bad = {abs(i): 1 - w[abs(i)] for i in e if abs(i) != v}
    tau = {i: w[i] for i in range(1, n + 1) if i not in (a, b)}
    assert recover_from_witness(n, H, Q, L, bad, tau) == w
    _F, _A, _R, move, _theta = run(data, 37 + flip)
    print("locked", flip, n, H, move, len(tau), flush=True)
    affine_trials(data)


def no_copy():
    # Both blocks are still satisfiable. Each now has a scope absent
    # from its partner. The specific implemented copy test must decline.
    H, n, Q, L, labels, _ = instance((28, 27))
    B = labels[1]
    r = tuple(B[abs(i)] * (1 if i > 0 else -1) for i in MASK[28])
    assert not restrict(Q + [r] + L, dict.fromkeys(range(1, H + 1), 0) | {B[5]: 1})
    F, A, R = renaming(H, Q + [r], L, 39)
    K = sorted(abs(i) for i in R[1 : n + 1])
    edges = [e for e in combinations(K, 2) if set(e) != set(map(abs, A[-1]))]
    assert copy_rule(F, A, edges) is None and choose(F + A, edges) is None
    print("decline", len(edges), flush=True)


def source_test():
    C = list(product((1, -1), (2, -2), (3, -3)))
    for off in (0, 1):
        data = instance((28, 27), C[off:], 3, off)
        H, n, Q, L, labels, _T = data
        F, A, R, move, theta = run(data, 99 + off)
        ok = []
        for v in product((0, 1), repeat=3):
            if not restrict(C[off:], dict(enumerate(v, 1))):
                ok.append(v)
        assert len(ok) == off
        for assignment in ok:
            # Give every occurrence wire its master value, separately
            # from the computation of the prohibition.
            ports = [0, 0, *assignment]
            for r in C[off:]:
                for z in r:
                    ports.extend([assignment[abs(z) - 1]] * 2 + [0, 0])
            t = representation(
                128,
                [sum(1 << i for i in e) for e in XOR]
                + [1 << i for i in range(1, 5)]
                + [(1 << 5) | 1],
            )
            w = dict.fromkeys(range(1, H + 1), 0)
            for e, p in zip(labels, ports, strict=True):
                for k in range(5, 129):
                    w[e[k]] = p & t[k] & 1
            w[labels[1][5]] ^= 1
            for i in range(1, n + 1):
                w[i] ^= off
            assert not restrict(Q + L, w)
            X = {abs(R[i]): u ^ (R[i] < 0) for i, u in w.items()}
            assert not restrict(F + A, X)
            Y = {i: X.get(s, 0) ^ u for i in X for s, u in [theta.get(i, (i, 0))]}
            assert not restrict(F + A, Y)
            i, j, x, y = move
            assert (Y[i], Y[j]) != (x, y)
        print("embedded", off, n, H, len(Q), move, len(ok), flush=True)


if __name__ == "__main__":
    template_tests()
    for u in (0, 1):
        locked(u)
    data = instance()
    print("four", test_alive(data, 37), test_alive(data, 38), flush=True)
    affine_trials(data)
    no_copy()
    source_test()
