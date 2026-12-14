"""Two exact input families. Verify JSONL in a separate checker process.

Optional --out DIR retains the graph headers and all later proof lines.
No matching witness, choice chart or barrier is passed to the reader.
"""
from collections import Counter
from itertools import combinations, product
import json
from pathlib import Path
from random import Random
from subprocess import run
import sys
from tempfile import TemporaryDirectory

import networkx as nx

from check_even_matching_equations_on_twin_hole_graphs import graph, doubled
from cubic_regular_matching_from_the_twin_hole_loads import twin, path_split, cubic, sample
from cubic_binary_counts_of_a_permuted_edge_list import PC, var, mul, plus, I
from proving_the_tutte_deficit_on_the_original_even_edge_bits import (
    compile_graph, find_barrier, write)
from read_a_binary_edge_count_proof import indicator, verify


def row_score(G, selected):
    order = sorted(tuple(sorted(e)) for e in G.edges)
    word = [0] + [int(e in selected) for e in order]
    score = 0
    for a in G:
        ids = [i for i, e in enumerate(order, 1) if a in e]
        miss = sum(all(word[i] for i in term) for term in indicator(ids)) % 2
        assert miss == (sum(word[i] for i in ids) != 1)
        score += miss
    return score, word


def modify(G):
    matched = nx.max_weight_matching(G, maxcardinality=True)
    used = {x for e in matched for x in e}
    u, v = sorted(set(G)-used)
    assert not G.has_edge(u, v)
    selected = {tuple(sorted(e)) for e in matched}
    assert row_score(G, selected)[0] == 2
    # Find a two-switch preserving every vertex degree and every selected edge.
    for a, b in product(sorted(G[u]), sorted(G[v])):
        if a == b or G.has_edge(a, b):
            continue
        H = G.copy()
        H.remove_edges_from([(u, a), (v, b)])
        H.add_edges_from([(u, v), (a, b)])
        assert dict(G.degree()) == dict(H.degree())
        fixed = selected | {(u, v)}
        lost, word = row_score(H, fixed)
        assert lost == 0 and len(fixed)*2 == len(H)
        return H, word, (u, v, a, b)
    raise AssertionError('need another matched pair')


def wrong_parity(G):
    assert nx.is_connected(G) and len(G) % 2 == 0
    use = set()
    load = Counter()
    for a, b in reversed(list(nx.dfs_edges(G, source=0))):
        if load[b] % 2 == 0:
            use.add(tuple(sorted((a, b))))
            load[a] += 1
            load[b] += 1
    assert all(load[x] % 2 == 1 for x in G)
    failures = row_score(G, use)[0]
    assert failures
    return failures


def gate_rows(size, instructions, assignment):
    """Realize all *extension* equations from proper ternary clauses."""
    positive, negative, xors = 0, 0, 0
    clauses = 0
    def lit(i):
        return var(abs(i)) ^ (I if i < 0 else frozenset())
    def violation(a, b, c):
        nonlocal clauses
        clauses += 1
        assert len({abs(a), abs(b), abs(c)}) == 3
        assert any(assignment[abs(v)] == int(v > 0) for v in (a, b, c))
        return mul(mul(lit(-a), lit(-b)), lit(-c))
    for z, (op, a, b) in enumerate(instructions, size+1):
        if op == 'and':
            positive += a > 0
            negative += a < 0
            pad = next(i for i in (1, 2, 3) if i not in (abs(a), abs(b)))
            A, B = [violation(i, -z, pad) ^ violation(i, -z, -pad) for i in (a, b)]
            assert violation(-a, -b, z) ^ A ^ mul(lit(a), B) == lit(z) ^ mul(lit(a), lit(b))
        else:
            xors += 1
            r = plus(violation(*(-i if f else i for i, f in zip((a, b, z), flags)))
                     for flags in product((0, 1), repeat=3) if sum(flags) % 2)
            assert r == lit(z) ^ lit(a) ^ lit(b)
    assert clauses == 5*(positive+negative) + 4*xors
    return clauses, 9*positive + 10*negative + 6*xors


def without_quintics(G, h, seed):
    """A full old assignment accepted by every axiom of degree below five."""
    first = Random(seed).sample(range(h), h)
    u = first.index(h-1)
    v = next(j for j in G[u] if G.degree(j) == 5)
    half = len(G)//2
    extra = {(u, v), (u+half, v+half)}
    selected = {(a+i, a+h+j) for a in (0, half)
                for i, j in enumerate(first) if j < h-1} | extra
    assert selected <= set(tuple(sorted(e)) for e in G.edges)
    assert row_score(G, selected)[0] == 2
    for j in G:
        d = sum(j in e for e in selected)
        assert d == 1 + (j in {v, v+half})
        if d == 2:
            assert G.degree(j) == 5
    print('degree-four control', u, v, v+half)


def explicit_bars(G):
    """Prepend literal bar variables to the JSONL proof, shifting fresh IDs.

    Extra counts replace each collected vertex input by the raw indicator
    and its derivation. Original unbarred Boolean rows are already charged.
    """
    m = len(G.edges)
    p = PC(2*m, max(3, max(dict(G.degree()).values())))
    edges = sorted(tuple(sorted(e)) for e in G.edges)
    for i in range(1, m+1):
        p.input(I ^ var(i) ^ var(m+i), ('complement', i))
    removed = 0
    for v in G:
        ids = [i for i, e in enumerate(edges, 1) if v in e]
        raw, changed = I, []
        for i in ids:
            term = var(i)
            others = [j for j in ids if j != i]
            for j in others:
                term = mul(term, var(m+j))
            raw ^= term
            for a, j in enumerate(others):
                factor = var(i)
                for b, k in enumerate(others):
                    if b != a:
                        factor = mul(factor, I ^ var(k) if b < a else var(m+k))
                changed.append((I ^ var(j) ^ var(m+j), factor))
        p.input(raw, ('barred', v))
        result = frozenset(indicator(ids))
        p.show(result, raw, *changed)
        removed += len(result)
    return (p.stats['peak'], p.stats['lines']-m-len(G),
            p.stats['monomials']-2*m-removed)


def replay(root, tag, G, S):
    H, bits, switch = modify(G)
    file = root/(tag+'.jsonl')
    with file.open('w') as stream:
        p, L = write(G, S, stream)
    assert L and I in p.known
    peak = p.stats['peak']
    assert peak == p.cap
    cost = p.stats.copy()
    height = max(p.depth)
    # The frozen extension list still gives a total definition on the repair.
    for op, a, b in p.schedule:
        x = bits[abs(a)] ^ (a < 0)
        y = bits[abs(b)] ^ (b < 0)
        bits.append((x & y) if op == 'and' else (x ^ y))
    assert len(bits) == p.top + 1
    definitions, additional = gate_rows(len(G.edges), p.schedule, bits)
    del p
    report = run([sys.executable, '-B', str(Path(__file__).with_name(
        'read_a_binary_edge_count_proof.py')), str(file)], capture_output=True,
        text=True, check=True).stdout.strip()
    with file.open() as stream:
        n, edges, cap = json.loads(next(stream))
        assert n == len(H) and len(edges) == len(H.edges)
        try:
            verify(n, H.edges, map(json.loads, stream), cap)
        except ValueError:
            rejected = True
        else:
            rejected = False
        assert rejected
    assert find_barrier(H) is None
    print(tag, 'bar cap and extra lines terms', *explicit_bars(G),
          'n m barrier L', n, len(edges), len(S), L, 'switch', switch,
          'parity misses', wrong_parity(G), 'lines terms', cost['lines'],
          cost['monomials'], 'proper clauses and extra lines', definitions, additional,
          'JSON bytes', file.stat().st_size, report)
    assert height >= 1


def alternatives():
    # Ternary definitions, all signs and both signs of an independent pad.
    def failure(*xs):
        p = I
        for x in xs:
            p = mul(p, I ^ x)
        return p

    u, v, z, p = [var(i) for i in range(1, 5)]
    for t, s, pad in product((0, 1), repeat=3):
        a, b, c = (x ^ I if f else x for x, f in ((u, t), (v, s), (p, pad)))
        binary = [failure(x, I ^ z, c) ^ failure(x, I ^ z, c ^ I) for x in (a, b)]
        result = failure(I ^ a, I ^ b, z) ^ binary[0] ^ mul(a, binary[1])
        assert result == z ^ mul(a, b)
        parity = plus(failure(*(x ^ I if q else x for x, q in zip((a, b, z), flags)))
                      for flags in product((0, 1), repeat=3) if sum(flags) % 2)
        assert parity == z ^ a ^ b


def carry(a, b, c, p, q):
    def ad(x, y, w):
        return x ^ y ^ w, x*y ^ (x ^ y)*w
    d, e, f = a*b, a*c, b*c
    s, h = ad(a, b, p)
    t, k = ad(s, c, q)
    assert h*s == d*p and h*c == d*c ^ (e ^ f)*p
    assert h*k == d*c*(p ^ q) ^ (d ^ e ^ f)*p*q
    assert h ^ k == d ^ e ^ f ^ (a ^ b ^ c)*(p ^ q) ^ p*q
    return t, h+k


def local():
    agree = parity_only = 0
    for a, b, c, p, q, u, v in product(range(2), repeat=7):
        x, y = carry(a, b, c, p, q), carry(a, c, b, u, v)
        if p+q == u+v:
            assert x == y
            agree += 1
        elif p ^ q == u ^ v:
            assert x[0] == y[0] and x[1] != y[1]
            parity_only += 1
    assert (agree, parity_only) == (48, 16)
    rect = 0
    for k in range(1, 5):
        for a, b, c, d in product(range(1 << k), repeat=4):
            assert (a+b)+(c+d) == (a+c)+(b+d) < 1 << (k+2)
            rect += 1
    assert rect == 69904
    for size in range(2, 7):
        for u in range(1, (1 << (size-2))+1):
            # Last column is zero because the vacancy word is one bit shorter.
            for value in range(1 << (size-1)):
                assert (value+u) % (1 << size) != u-1
            assert ((1 << size)-1+u) % (1 << size) == u-1
    rng = Random(1)
    for n in [4, 8, 16, 32]:
        p = PC(n, 3)
        data = [var(i+1) for i in range(n)]
        p.compare(data, rng.sample(data, n))
    print('carry equal, parity mistakes, rectangles', agree, parity_only, rect,
          '32-slot permutation', dict(p.stats), max(p.depth))


def small():
    tally = Counter()
    for n in range(1, 6):
        possible = list(combinations(range(n), 2))
        for m in range(1 << len(possible)):
            G = nx.Graph()
            G.add_nodes_from(range(n))
            G.add_edges_from(e for i, e in enumerate(possible) if m >> i & 1)
            S = find_barrier(G)
            if S is None:
                tally['match'] += 1
                continue
            events = []
            p, L = compile_graph(G, S, events.append)
            verify(n, G.edges, events, p.cap)
            tally['count' if L else 'odd'] += 1
    print('graphs through five vertices', dict(tally))


def main(root):
    local()
    alternatives()
    small()
    for h, edges in [(2, [(0, 0), (1, 0)]), (3, [(0, 0), (1, 0), (2, 1)]),
                     (4, sample(3, 17))]:
        D = twin(h, h-1, edges)
        T = path_split(D)
        C = cubic(T)
        # Removing both sockets frees one odd cap per socket. The old
        # deficiency is unchanged and the compiler rechecks the components.
        S = find_barrier(T) | {i+j for i in range(len(T), len(C), 12) for j in (0, 1)}
        replay(root, 'cubic'+str(h), C, S)
    h = 20
    n, edges, _ = doubled(h, graph(h, 4))
    G = nx.Graph(edges)
    assert len(G) == n and max(d for _, d in G.degree()) == 5
    without_quintics(G, h, 4)
    replay(root, 'twin20', G, set(range(h, 2*h-1)))


if __name__ == '__main__':
    if len(sys.argv) == 3 and sys.argv[1] == '--out':
        folder = Path(sys.argv[2])
        folder.mkdir(exist_ok=False)
        main(folder)
    else:
        assert len(sys.argv) == 1
        with TemporaryDirectory() as folder:
            main(Path(folder))
