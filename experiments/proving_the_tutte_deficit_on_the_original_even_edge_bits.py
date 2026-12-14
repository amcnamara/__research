"""Compile a given Tutte barrier on the literal edge bits at native PC degree.

The only non-input names are signed two-argument AND and XOR definitions.
The graph need not have a bipartition. Hall witnesses are a special case.
"""
from itertools import combinations
import networkx as nx

from cubic_binary_counts_of_a_permuted_edge_list import PC, O, I, var, mul, plus, constant


def vertex(P, ids, number):
    """Recover the parity and every distinct pair from exactly one indicator."""
    xs = tuple(var(i) for i in ids)
    n = len(xs)
    # Exact failure function over F2, collected before measuring degree.
    masks = sorted(range(1, 1 << n), key=int.bit_count)
    f = frozenset([()] + [tuple(vid for i, vid in enumerate(ids)
                                if mask >> i & 1) for mask in masks if mask.bit_count() % 2])
    P.input(f, ('vertex', number))
    if not n:
        return
    names = {0: I}
    raw = {0: I}
    for s in masks:
        i = s.bit_length()-1
        r = s ^ (1 << i)
        a = xs[i]
        names[s] = P.pair(names[r], a)
        raw[s] = mul(raw[r], a)
        # At even arity the top monomial cancels.
        if s.bit_count() <= P.cap:
            P.show(names[s] ^ raw[s], names[s] ^ mul(names[r], a),
                   (names[r] ^ raw[r], a))
    odd = [0] + [s for s in masks if s.bit_count() % 2]
    lifted = P.show(plus(names[s] for s in odd), f, *(names[s] ^ raw[s] for s in odd))

    def multiply(a, b):
        # m_a m_b = m_(a union b), with one explicit field line if needed.
        x, y = names[a], names[b]
        z = names[a | b]
        result = mul(x, y) ^ z
        if result in P.known:
            return result
        j = 1 << (b.bit_length()-1)
        c = names[j]
        if j != b:
            return P.show(result, (y ^ mul(names[b ^ j], c), x),
                          (multiply(a, b ^ j), c), multiply(a | (b ^ j), j))
        k = 1 << (a.bit_length()-1)
        d = names[k]
        # If j > k the direct definition above already supplied the product.
        assert j <= k
        if j == k:
            return P.show(result, (x ^ mul(names[a ^ k], d), d ^ I),
                          (d ^ mul(d, d), names[a ^ k]))
        return P.show(result, (x ^ mul(names[a ^ k], d), c),
                      (multiply(a ^ k, b), d), z ^ mul(names[(a ^ k) | b], d))

    for s in masks:
        if s.bit_count() == 2:
            P.show(names[s], (lifted, names[s]), *(multiply(s, b) for b in odd))
            a, b = [x for i, x in enumerate(xs) if s >> i & 1]
            P.show(mul(a, b), names[s], names[s] ^ mul(a, b))
        elif s.bit_count() > 2:
            j = 1 << (s.bit_length()-1)
            P.show(names[s], names[s] ^ mul(names[s ^ j], names[j]), (names[s ^ j], names[j]))
    P.show(I ^ plus(xs), lifted, *(names[s] for s in odd if s.bit_count() > 1))


def envelope(n):
    return 1 << (max(n, 1)-1).bit_length()


def pad(data, length):
    assert len(data) <= length
    return tuple(data) + (O,)*(length-len(data))


def implies(P, marker, a, b):
    """If marker=a*b then marker*a=marker."""
    P.show(marker ^ mul(marker, a), (marker ^ mul(a, b), a ^ I), (mul(a, a) ^ a, b))


def collapse(P, a, b, x, y, z):
    """Two words are zero off the low bit, with disjoint low markers."""
    assert len(a) == len(b)
    size = len(a)+1
    P.congruent(a, b, (x,), (y,), size)
    out = P.add(a, b, size)
    ref = P.add((x,), (y,), size)
    P.show(out[0] ^ z, out[0] ^ ref[0], ref[0] ^ x ^ y, x ^ y ^ z)
    P.show(ref[1], ref[1] ^ mul(x, y), mul(x, y))
    for v, r in zip(out[1:], ref[1:]):
        P.show(v, v ^ r, r)
    return out


def mark_component(P, edges):
    """Propagate a unique odd-child mark in a balanced parity tree."""
    data = pad([var(i) for i in edges], envelope(len(edges)))
    assert P.parity(data) ^ I in P.known
    chosen = {}

    def walk(positions, leaves, m):
        q = P.parity(leaves)
        assert m ^ mul(m, q) in P.known
        if len(leaves) == 1:
            if positions[0]:
                chosen[positions[0]] = m
            else:
                assert m in P.known
            return (m,)
        j = len(leaves)//2
        a, b = P.parity(leaves[:j]), P.parity(leaves[j:])
        x, y = P.pair(m, a), P.pair(m, b)
        P.show(m ^ x ^ y, m ^ mul(m, q), (q ^ a ^ b, m),
               x ^ mul(m, a), y ^ mul(m, b))
        implies(P, x, m, a)
        implies(P, x, a, m)
        implies(P, y, b, m)
        P.show(mul(x, y), (m ^ x ^ y, x), x ^ mul(x, m), x ^ mul(x, x))
        L = walk(positions[:j], leaves[:j], x)
        R = walk(positions[j:], leaves[j:], y)
        return collapse(P, L, R, x, y, m)

    result = walk(list(edges)+[0]*(len(data)-len(edges)), data, I)
    assert all(x ^ v in P.known for x, v in zip(result, constant(1, len(result))))
    return chosen, pad([chosen[i] for i in edges], len(data))


def fill(P, ids, chosen):
    xs = tuple(chosen[i] for i in ids)
    for i, j in combinations(ids, 2):
        x, y, a, b = chosen[i], chosen[j], var(i), var(j)
        P.show(mul(x, b), (x ^ mul(x, a), b), (mul(a, b), x))
        P.show(mul(x, y), (y ^ mul(y, b), x), (mul(x, b), y))
    v = P.parity(xs) ^ I
    for i, x in enumerate(xs):
        P.show(mul(v, x), (v ^ I ^ plus(xs), x), x ^ mul(x, x),
               *(mul(x, y) for j, y in enumerate(xs) if i != j))
    data = pad(xs+(v,), envelope(len(xs)+1))

    def one(row):
        if len(row) == 1:
            return (row[0],), row[0]
        j = len(row)//2
        a, x = one(row[:j])
        b, y = one(row[j:])
        P.show(mul(x, y), (x ^ plus(row[:j]), y), (y ^ plus(row[j:]), plus(row[:j])),
               *(mul(p, q) for p in row[:j] for q in row[j:]))
        z = P.xor(x, y)
        P.show(z ^ plus(row), z ^ x ^ y, x ^ plus(row[:j]), y ^ plus(row[j:]))
        return collapse(P, a, b, x, y, z), z

    word, z = one(data)
    P.show(z ^ I, z ^ plus(data), plus(data) ^ I)
    P.show(word[0] ^ I, word[0] ^ z, z ^ I)
    return data, v


def known_count(P, groups, length):
    """Pack padded blocks from large to small, then merge known counts."""
    assert sum(map(len, groups)) <= length
    stream = []
    blocks = {}
    for row in sorted(groups, key=len, reverse=True):
        n = len(row)
        assert n and n & (n-1) == 0 and len(stream) % n == 0
        blocks[len(stream), n] = 1
        stream.extend(row)
    items = pad(stream, length)

    def solve(i, n):
        if (i, n) in blocks or i >= len(stream):
            value = blocks.get((i, n), 0)
            word = P.count(items[i:i+n])
        else:
            half = n//2
            a, x = solve(i, half)
            b, y = solve(i+half, half)
            value = x+y
            P.congruent(a, b, constant(x, len(a)), constant(y, len(b)), n.bit_length())
            word = P.add(a, b, n.bit_length())
        assert all(p ^ q in P.known for p, q in zip(word, constant(value, len(word))))
        return word, value

    word, value = solve(0, length)
    assert value == len(groups)
    return items, word


def finish(P, demands, places, extra):
    """Take just one more odd component than available places."""
    u = len(demands)
    assert len(places) == u-1 == len(extra)
    L = envelope(max(sum(map(len, demands)), sum(map(len, places)), len(extra)))
    raw, a = known_count(P, demands, L)
    target, b = known_count(P, places, 2*L)
    remaining = pad(extra, L)
    w = P.count(remaining)
    P.compare(raw+remaining, target)
    length = len(b)
    assert length == len(a)+1 == len(w)+1
    A, B = constant(u, length), constant(u-1, length)
    # At every column the unknown addend must be one. At the final
    # column its actual bit is zero, even for all occupied extra slots.
    carry = val = O
    for i in range(length):
        x, y = (a[i], w[i]) if i < len(a) else (O, O)
        z, nextcarry = P.col(x, y, carry)
        P.show(z ^ B[i], z ^ b[i], b[i] ^ B[i])
        P.show(y ^ I, z ^ x ^ y ^ carry, z ^ B[i], x ^ A[i], carry ^ val)
        if i == length-1:
            assert y == O and I in P.known
            return L
        v = P.col(A[i], I, val)[1]
        P.show(nextcarry ^ v, nextcarry ^ mul(x, y) ^ mul(x ^ y, carry),
               (x ^ A[i], y ^ carry), (y ^ I, A[i] ^ carry), (carry ^ val, A[i] ^ I))
        carry, val = nextcarry, v
    raise AssertionError


def find_barrier(G):
    """The Gallai–Edmonds neighbor set, by one vertex deletion per test."""
    best = len(nx.max_weight_matching(G, maxcardinality=True))
    if 2*best == len(G):
        return None
    D = {a for a in G if len(nx.max_weight_matching(
        G.subgraph(set(G)-{a}), maxcardinality=True)) == best}
    return set().union(*(set(G[u]) for u in D))-D


def compile_graph(G, S, dump=None):
    assert not G.is_directed() and not G.is_multigraph() and not nx.number_of_selfloops(G)
    edges = {tuple(sorted(e)): i+1 for i, e in enumerate(sorted(tuple(sorted(e)) for e in G.edges))}
    cap = max([3] + [d - int(d % 2 == 0) for _, d in G.degree()])
    P = PC(len(edges), cap, dump)
    incident = {u: sorted(edges[tuple(sorted((u, v)))] for v in G[u]) for u in G}
    for u in sorted(G):
        vertex(P, incident[u], u)
    assert S is not None and set(S) <= set(G)
    components = [C for C in nx.connected_components(G.subgraph(set(G)-set(S))) if len(C) % 2]
    assert len(components) > len(S)
    chosen = {}
    demands = []
    slots = {a: [] for a in S}
    for C in components[:len(S)+1]:
        boundary = []
        for a in sorted(S):
            for v in sorted(C.intersection(G[a])):
                e = edges[tuple(sorted((v, a)))]
                slots[a].append(e)
                boundary.append(e)
        values = tuple(var(i) for i in boundary)
        padded = pad(values, envelope(len(values)))
        P.show(I ^ P.parity(padded), P.parity(padded) ^ plus(values),
               *(I ^ plus(var(i) for i in incident[u]) for u in C))
        if not boundary:
            assert I in P.known
            return P, 0
        marks, group = mark_component(P, boundary)
        chosen.update(marks)
        demands.append(group)
    places = []
    extra = []
    for a in sorted(S):
        group, v = fill(P, slots[a], chosen)
        places.append(group)
        extra.append(v)
    L = finish(P, demands, places, extra)
    assert I in P.known
    return P, L


def write(G, S, stream):
    """One graph header then proof instructions consumable by the checker."""
    import json
    assert set(G) == set(range(len(G)))
    edges = sorted(tuple(sorted(e)) for e in G.edges)
    assert max(dict(G.degree()).values(), default=0) <= 5
    cap = max([3] + [d - int(d % 2 == 0) for _, d in G.degree()])
    def emit(item):
        stream.write(json.dumps(item, separators=(',', ':'))+'\n')
    emit((len(G), edges, cap))
    return compile_graph(G, S, emit)
