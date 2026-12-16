"""Movement of the word register on a signed switch instance.

The recognition, decoding, Gaussian solve and path selection get only the
scrambled ternary rows, active affine forms, and requested movement budget.
Measure the failure of a fresh public row and also test the erased variant.
"""
from collections import Counter, defaultdict
from itertools import combinations, product
from math import ceil, isqrt, log1p
from random import Random

import networkx as nx
import numpy as np

from correcting_unknown_triples_before_the_forced_sign import (
    canon, link_rows, scope, sign, violates, parity,
)
from lifting_a_public_hash_to_four_site_switches import tie


def arcs(s):
    """Hoory, Linial and Wigderson 8.1. Include inverse directions
    even at a loop. One successor and one matched port per port.
    """
    out = []
    A = np.zeros((s*s, s*s))
    for x, y in product(range(s), repeat=2):
        g = x*s+y
        for i in range(8):
            a, b = x, y
            eps = 1 if i < 4 else -1
            if i & 1:
                b += eps*(2*x+((i >> 1) & 1))
            else:
                a += eps*(2*y+((i >> 1) & 1))
            h = (a % s)*s + b % s
            A[g, h] += 1
            out.append((8*g+(i+1) % 8, 8*h+(i ^ 4)))
    assert all(out[j][1] == i and j != k for i, (k, j) in enumerate(out))
    assert np.array_equal(A, A.T)
    assert max(abs(np.linalg.eigvalsh(A)[:-1]), default=0) <= 5*2**.5 + 1e-10
    return out


def make(M, edges):
    s = isqrt(M-1)+1
    pair_arcs = arcs(s)
    L = len(pair_arcs)
    T = L-M
    rows = set()
    ports = []
    n = 0
    for _ in range(M):
        U, V, W = [list(range(n+2*j*L+1, n+2*(j+1)*L+1, 2)) for j in range(3)]
        n += 6*L
        for i, (j, k) in enumerate(pair_arcs):
            for a, c in ((U[i], V[i]), (V[i], W[i]),
                         (W[i], U[j]), (W[i], U[k])):
                n += 1
                rows.update(link_rows((a, a+1, n), (n, c, -c-1)))
        ports.append(V)
    nxt = [0]*M
    for v in range(M):
        for a in ports[v][:T]:
            n += 1
            rows.update(tie(a, a+1, n))
        nxt[v] = T
    for i, j in edges:
        a, c = ports[i][nxt[i]], ports[j][nxt[j]]
        nxt[i] += 1
        nxt[j] += 1
        n += 1
        rows.update(link_rows((a, a+1, n), (c, c+1, n)))
        rows.update(tie(a, a+1, n))
    assert n == 10*L*M+M*T+len(edges) and max(nxt) <= L
    assert len(rows) == 32*L*M+2*M*T+10*len(edges)
    assert all(min(c) < 0 < max(c) for c in rows)
    assert max(Counter(abs(x) for c in rows for x in c).values()) <= 14
    return n, rows


def scramble(rows, n, rng):
    perm = [i * rng.choice((1, -1)) for i in range(1, n+1)]
    rng.shuffle(perm)
    return {canon(sign(x) * perm[abs(x)-1] for x in c) for c in rows}


def unpack(rows):
    """Opposite vertices in a four-cycle are port pairs. A fifth
    edge marks the input with priority at an external connection.
    """
    links = defaultdict(nx.Graph)
    triple = {}
    for c in sorted(rows):
        assert tuple(-x for x in c) in rows
        if c[0] < 0:
            continue
        key = scope(c)
        assert key not in triple
        triple[key] = {abs(x): sign(x) for x in c}
        for y in key:
            links[y].add_edge(*(key-{y}))

    def relation(x, y, z):
        d = triple[frozenset((x, y, z))]
        # Besides y the clause is (lit z, lit x).
        # To protect on x,y the two literal values must differ.
        return int(d[x] == d[y])

    def arm(y, u, v):
        pairs = tuple(sorted(u))
        j = min(v)
        r = tuple(relation(i, y, j) for i in pairs)
        return pairs, r[0]^r[1], r[0]

    direct, jobs, reward = {}, {}, {}
    G = nx.Graph()
    for y, g in links.items():
        if g.size() == 1:
            a, b = sorted(g.nodes)
            reward[y] = ((a, b), relation(a, y, b)^relation(b, y, a),
                         relation(a, y, b))
            continue
        if len(g) != 4 or min(dict(g.degree()).values()) < 2:
            assert nx.is_forest(g)
            continue
        assert g.size() in (4, 5)
        if g.size() == 4:
            a = min(g.nodes)
            v = set(g[a])
            u = set(g)-v
            assert len(v) == len(u) == 2 and all(g.has_edge(i, j) for i in u for j in v)
            first, second = arm(y, u, v), arm(y, v, u)
            direct[y] = (first, second)
            assert not G.has_edge(first[0], second[0])
            G.add_edge(first[0], second[0], arms=(first, second))
        else:
            u = {i for i in g if g.degree(i) == 3}
            v = set(g)-u
            assert len(u) == len(v) == 2
            jobs[y] = (arm(y, u, v), arm(y, v, u))
    groups = sorted(nx.connected_components(G), key=min)
    who = {pair: j for j, comp in enumerate(groups) for pair in comp}
    idle = {pair: b for pair, b, _ in reward.values()}
    for comp in groups:
        start = min(x for x in comp if x in idle)
        for a, b in nx.bfs_edges(G, start, sort_neighbors=sorted):
            one, two = G.edges[a, b]['arms']
            if one[0] != a:
                one, two = two, one
            val = two[1]^one[1]^idle[a]^1
            assert idle.setdefault(b, val) == val
    assert len(who)*2+len(jobs)+len(direct)+len(reward) == len(links)
    for one, two in direct.values():
        assert one[1]^two[1]^idle[one[0]]^idle[two[0]] == 1
    J = nx.Graph()
    J.add_nodes_from(range(len(groups)))
    for one, two in jobs.values():
        assert idle[one[0]] == one[1] and idle[two[0]] == two[1]
        i, j = who[one[0]], who[two[0]]
        assert i != j and not J.has_edge(i, j)
        J.add_edge(i, j)

    def chart(on):
        assigned = {i: (i, 0) for i, _ in idle}
        val = {}
        for (i, j), bit in idle.items():
            val[i, j] = bit ^ int(who[i, j] in on)
            assigned[j] = (i, val[i, j])
        for y, (one, two) in {**direct, **jobs}.items():
            pair, bit, b = one if val[one[0]] == one[1] else two
            assert val[pair] == bit
            assigned[y] = (pair[0], b)
        for y, (pair, bit, b) in reward.items():
            assigned[y] = (pair[0], b) if bit == val[pair] else (y, 0)
        assert set(assigned) == set(links)
        assert set(Counter(i for i, _ in assigned.values()).values()) <= {1, 3, 4}
        return assigned

    def pieces(i):
        # Changing just component i can only affect these sites.
        return ({a for p in groups[i] for a in p}
                | {y for y, (u, v) in direct.items() if who[u[0]] == i}
                | {y for y, (u, v) in jobs.items() if i in (who[u[0]], who[v[0]])}
                | {y for y, a in reward.items() if who[a[0]] == i})
    return J, chart, pieces


def bipartite(J):
    left = {u for u, v in nx.bipartite.color(J).items() if v}
    match = nx.bipartite.maximum_matching(J, top_nodes=left)
    cover = nx.bipartite.to_vertex_cover(J, match, top_nodes=left)
    return set(J)-cover


def choose(chart, rows, forms):
    pivots = sorted({a for a, b in chart.values()})
    pos = {a: j for j, a in enumerate(pivots)}
    # The signed product must protect each original row somewhere.
    for c in rows:
        terms = {(a, b ^ int(x < 0)) for x in c for a, b in [chart[abs(x)]]}
        assert any((a, 1-b) in terms for a, b in terms)
    basis = {}
    n = len(chart)
    # Active rows, transposed. Bit 0 holds the public constant.
    rhs = forms[0]
    columns = [0]*len(pivots)
    for x, (a, b) in chart.items():
        columns[pos[a]] ^= forms[x]
        if b:
            rhs ^= forms[x]
    for j, col in enumerate(columns):
        vic = 1 << j
        while col:
            top = col.bit_length()
            if top not in basis:
                basis[top] = col, vic
                break
            v, w = basis[top]
            col, vic = col ^ v, vic ^ w
    code = 0
    while rhs:
        if rhs.bit_length() not in basis:
            return None
        v, w = basis[rhs.bit_length()]
        rhs, code = rhs ^ v, code ^ w
    out = [1] + [0]*n
    for x, (a, b) in chart.items():
        out[x] = b ^ (code >> pos[a] & 1)
    test = 0
    for i, bit in enumerate(out):
        if bit:
            test ^= forms[i]
    assert not test
    return out
def sign_trial(target):
    from one_activation_body_for_all_hashes_and_parity_masks import Alphabet
    n = len(target)-1
    f = Alphabet(n)
    x = sum(v << i for i, v in enumerate(target[1:]))
    t = n.bit_length()**2-1
    u, x2, tag = x, f.mul(x, x), 1
    for i in range(t):
        tag |= u << (1+i*f.degree)
        if i in (0, 1, 4):
            assert u == f.power(x, 2*i+1)
        if i+1 < t:
            u = f.mul(u, x2)
    mask = Random(904).getrandbits(1+t*f.degree)
    answers = tuple(z ^ parity(mask & tag) for z in (0, 1))
    assert answers[0] != answers[1]
    print('odd powers', n, 1+t*f.degree, tag.bit_count(), answers)



def scan_path(rows, start, target, batches, k):
    by_site = defaultdict(list)
    for c in rows:
        for lit in c:
            by_site[abs(lit)].append(c)

    x = start.copy()
    def missed(c):
        return not any(x[abs(j)] ^ (j < 0) for j in c)

    P = 1 << (len(rows)-1).bit_length()
    assert not any(map(missed, rows))
    history = []
    loss = 0
    for batch in batches:
        for j in range(0, len(batch), k):
            update = batch[j:j+k]
            history.append((update, loss))
            for i in update:
                loss -= sum(map(missed, by_site[i]))
                x[i] ^= 1
                loss += sum(map(missed, by_site[i]))
            assert 0 <= loss < P
        assert loss == 0
    assert x == target and not any(map(missed, rows))
    log_pass = sum(log1p(-r/P) for u, r in history)
    # Cost of a counterfactual first measurement in each state of the
    # unprobed circuit. Include inverse transfers, with updated costs.
    integrated = sum(r for _, r in history)
    back = 0
    for update, r in reversed(history):
        back += loss
        for i in reversed(update):
            loss -= sum(map(missed, by_site[i]))
            x[i] ^= 1
            loss += sum(map(missed, by_site[i]))
        assert loss == r
    assert back == integrated and x == start
    return len(history), integrated/P, -log_pass


def public_cases():
    for m in (1, 2, 3):
        M = 2*m+1
        L = 8*(isqrt(M-1)+1)**2
        src = nx.complete_bipartite_graph(m, m+1)
        n, cs = make(M, sorted(src.edges()))
        D = 3*M*L+(L-M)*(m+1)
        rng = Random(9001+m)
        rows = scramble(cs, n, rng)
        J, chart, pieces = unpack(rows)
        on = bipartite(J)
        assert nx.is_isomorphic(src, J) and len(on) == m+1
        print('scrambled', M, n, L, D, len(rows), 'all pairs and maximum restored')
        q = 1 << (n+1).bit_length()
        # Try three public widths independently, with all columns drawn
        # up to the full public tail. Report misses as well as hits.
        outcomes, selected = [], []
        for width in (D-4, D, D+1):
            mask = (1 << width)-1
            cols = [rng.getrandbits(q-1) & mask for _ in range(n+1)]
            answer = choose(chart(on), rows, cols)
            outcomes.append(answer is not None)
            if answer is not None:
                selected.append(answer)
        print('hits', outcomes)
        target = selected[-1]
        if m == 1:
            sign_trial(target)
        start = choose(chart(set()), rows, [0]*(n+1))
        assert start != target
        prev, visited, batches, changed = start, set(), [], set()
        for i in sorted(J):
            visited.add(i)
            changed |= pieces(i)
            roots = chart(on & visited)
            partial = [1]+[r ^ (target[a] if a in changed else start[a])
                           for a, r in (roots[j] for j in range(1, n+1))]
            flips = [j for j in range(1, n+1) if prev[j] != partial[j]]
            assert set(flips) <= pieces(i)
            batches.append(flips)
            prev = partial
        P = 1 << (len(rows)-1).bit_length()
        for k in (1, L//8, L):
            t, loss, exponent = scan_path(rows, start, target, batches, k)
            if k <= L//8:
                assert loss >= (m+1)*L**2/(32768*k*P)
            assert exponent >= loss
            print('batch', k, t, 'sum failure and minus log joint',
                  round(loss, 7), round(exponent, 7))


def quantum_rows():
    """Three changing sites in a real print, all flags including failures.
    Each probe uses one common uniformly chosen padded row across the
    superposition. A flag-dependent complex unitary follows the probe.
    With the probe reversed first, there is no record or attenuation.
    """
    n, rows = make(3, [(0, 1), (0, 2)])
    L = 32
    # First vertex. Set the private count exactly at 3L/8 before
    # accessing three more ports in superposition.
    V = [1+2*(L+i) for i in range(L)]
    base = 1 | sum(1 << a for a in V[:3*L//8])
    todo = V[3*L//8:3*L//8+3]
    words = [base | sum((j >> i & 1) << a for i, a in enumerate(todo))
             for j in range(8)]
    P = 1 << (len(rows)-1).bit_length()
    F = np.zeros((8, P))
    for i, x in enumerate(words):
        F[i, :len(rows)] = [violates(x, c) for c in sorted(rows)]
    fact = ((1-F) @ (1-F).T/P, F @ F.T/P)
    bad = np.diag(fact[1])
    assert min(bad) > 0 and max(bad) > min(bad)
    # In this subspace progress is the exact clipped count.
    # Use the tight step comparison here instead of the universal constant.
    val = np.array([j.bit_count() for j in range(8)])
    c = max((val[i ^ (1 << q)]-val[i])/bad[i] for i in range(8) for q in range(3))
    rate = (1-np.exp(-1))/c
    wt = np.exp(rate*val)
    start = np.zeros((8, 8), complex)
    start[0, 0] = 1
    rho, plain, erased = [start], start, start

    def rotate(t, flag):
        x = .62+.21*flag
        y = np.exp(1j*(t+1)*(.38-.4*flag))
        U = np.cos(x)*np.eye(8, dtype=complex)
        bit = 1 << (t % 3)
        for i in range(8):
            U[i ^ bit, i] = (y if i & bit else -y.conjugate())*np.sin(x)
        assert np.linalg.norm(U @ U.conj().T-np.eye(8)) < 1e-12
        return U

    exposure, last = 0, 1
    for t in range(12):
        U = [rotate(t, f) for f in range(2)]
        exposure += bad @ plain.diagonal().real
        plain = U[0] @ plain @ U[0].conj().T
        # XOR the individual row bit to a zero qubit and erase it
        # coherently with the same row. No lost off-diagonal entries.
        # Apply the controlled XOR on both basis columns, twice.
        hit = F.astype(int)[..., None]
        table = np.arange(2)[None, None, :] ^ hit
        two = np.take_along_axis(table, table, axis=-1)
        assert np.all(two == np.arange(2))
        same = (two[:, :, 0] == 0).astype(float)
        erased = U[0] @ (erased * (same @ same.T/P)) @ U[0].conj().T
        assert np.linalg.norm(plain-erased) < 1e-12
        nxt = [np.zeros_like(start) for _ in range(len(rho)+1)]
        for j, block in enumerate(rho):
            for f in range(2):
                nxt[j+f] += U[f] @ (block*fact[f]) @ U[f].conj().T
        rho = nxt
        assert abs(sum(x.trace().real for x in rho)-1) < 1e-12
        now = sum(np.exp(-j)*(wt @ x.diagonal().real) for j, x in enumerate(rho))
        assert now <= last+1e-12
        last = now
    assert val @ plain.diagonal().real <= c*exposure
    assert np.linalg.norm(plain-sum(rho)) > 1e-3
    print('real rows all flags', n, P, round(last, 9), 'none failed',
          round(rho[0].trace().real, 9), 'end probabilities',
          [round(float(r[-1, -1].real), 8) for r in (rho[0], sum(rho), plain)])


if __name__ == '__main__':
    for u in range(1, 14):
        arcs(u)
    public_cases()
    quantum_rows()
