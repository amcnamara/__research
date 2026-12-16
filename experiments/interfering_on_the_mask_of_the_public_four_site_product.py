"""One printed consistency graph, two erased controls, and an exact score bound.

Run with Python 3, NetworkX, NumPy and the dependencies of the parent script.
Only the check uses a finite enumeration. The graph and its port directions are
read off the scrambled public 3-clauses. Optional --tags evaluates the full
first-hit power-sum mask instead of only its translated linear block.
"""
from math import factorial
from random import Random
import sys

import networkx as nx
import numpy as np

from correcting_unknown_triples_before_the_forced_sign import canon, parity
from crossing_the_public_switches_under_fresh_clause_checks import unpack, choose
from lifting_a_public_hash_to_four_site_switches import Lift, graph, tables
from one_activation_body_for_all_hashes_and_parity_masks import Alphabet


def scrambled(rng):
    tabs = tables(3, [(1, 2, 3)], (2, 4))
    verts, edges = graph(tabs)
    lift = Lift(len(verts), edges)
    perm = list(range(1, 1+lift.n))
    rng.shuffle(perm)
    # Permute sites, preserving both constant solutions.
    return {canon(perm[abs(x)-1]*(-1 if x < 0 else 1) for x in c)
            for c in lift.rows}


def directions(g, chart):
    idle = chart(set())
    dirs = []
    for i in sorted(g):
        active = chart({i})
        a, b = min((x, y) for x, (y, z) in idle.items()
                   if active[x] == (y, 1 ^ z))
        assert a != b and idle[a][1] == 0
        # Site a in {1,...,n} indexes the a-th mask bit, after the leading 1.
        dirs.append((1 << a) | (1 << b))
    assert sum(dirs).bit_count() == 2*len(dirs)
    return dirs


def matrices(g):
    n = len(g)
    assert sorted(g) == list(range(n))
    codes = [0]+[sum(1 << i for i in c)
                 for c in nx.enumerate_all_cliques(nx.complement(g))]
    layers = [x.bit_count() for x in codes]
    assert np.bincount(layers).tolist() == [1, 15, 50, 68, 41, 11, 1]
    up = np.array([[int((a ^ b).bit_count() == 1 and a > b)
                    for b in codes] for a in codes], dtype=np.int64)
    assert int(up.sum()) == 544
    return codes, up


def push(up, rounds=7):
    # object arrays use unbounded Python integers.
    u = up.astype(object)
    cur = u.T
    for j in range(rounds):
        cur = u @ cur - cur @ u
        print('bracket', j+1, 'nonzero', np.count_nonzero(cur),
              'peak', np.max(np.abs(cur)))
    assert np.count_nonzero(cur) == 1
    top, start = (x.item() for x in np.nonzero(cur))
    assert start == 0 and cur[top, start] == -factorial(7)
    return top


# Even Chebyshev coefficients in units of 1/10000, for T_2 through T_92.
# Found by maximizing a margin on subsets of T, against a multiple of
# |I|-3. No numerical solver is used to verify the actual matrix bounds.
COEFF = (
    -10000, -4797, 10000, -3219, 3342, 10000, -3062, -1286, 3886, -4417,
    -10000, -4741, 10000, -10000, -4048, 7542, 10000, -10000, 8300, 2867,
    -10000, 10000, -1917, -10000, -1896, 10000, -2519, -10000, -10000,
    -10000, -7007, 10000, -4576, -10000, 10000, 7083, -10000, 10000,
    -10000, -7500, 10000, -261, 3263, -10000, 6108, 10000,
)


def centered(A):
    """Return numerator and denominator for F = f(A) - f(A)[0,0] I."""
    # Recurrence for 7^j T_j(A/7) using only adjacency lists.
    I = np.eye(len(A), dtype=np.int64).astype(object)
    G = 0*I
    prev, cur = I, A.astype(object)
    near = [np.flatnonzero(row) for row in A]
    for j in range(2, 2*len(COEFF)+1):
        product = np.stack([cur[js].sum(axis=0) for js in near])
        prev, cur = cur, 2*product-49*prev
        if j % 2 == 0:
            G = G*49+COEFF[j//2-1]*cur
    assert np.array_equal(G, G.T)
    return G-I*G[0, 0], 10000*7**(2*len(COEFF))


def positive(M):
    """Integer positive definiteness test by conservative Schur steps.

    Round each entry of the Schur complement DOWN by <1, subtract its
    dimension from every diagonal. This gives a Loewner lower bound since
    the symmetric rounding error has operator norm at most that dimension.
    """
    assert np.array_equal(M, M.T)
    while len(M):
        v = M[0, 0]
        assert v > 0
        c = M[1:, 0]
        M = M[1:, 1:] + ((-c[:, None]*c) // v)
        M[np.diag_indices(len(M))] -= len(M)


def check(codes, up, target):
    T = codes[target]
    assert T.bit_count() == 6
    # J is the compression of translation by the unknown true mode vector.
    J = np.array([[int(a ^ b == T) for a in codes] for b in codes],
                 dtype=np.int64).astype(object)
    assert int(J.sum()) == 64
    assert all(bool(r.sum()) == (x | T == T) for x, r in zip(codes, J))
    A = up+up.T
    I = np.eye(len(A), dtype=np.int64).astype(object)
    F, den = centered(A)
    assert F[0, 0] == 0
    H = np.diag(A.sum(axis=0)).astype(object)-A
    assert H[0, 0] == 15

    def diagonal(base):
        # On the face q = ((base+1)/base)^(size-3). Off the face use
        # 1/4096, and on illegal sets (not in this matrix) use 4096.
        d = 4096*(base*(base+1))**3
        q = np.array([4096*(base+1)**x.bit_count()*base**(6-x.bit_count())
                      if x | T == T else d//4096 for x in codes], dtype=object)
        assert all(q[i]*q[j] == d*d for i, j in zip(*np.nonzero(J)))
        return np.diag(q), d

    # G = 4095/4096 I + F/100.
    Q, d = diagonal(400)
    G = 4095*I*(100*den)+4096*F
    positive(d*G-(4096*100*den)*Q)
    print('adjacency', len(A), 'complement pairs', int(J.sum())//2,
          'initial 4095/4096, tilted diagonal dominated')

    # The Laplacian H is twice the sum of site heat baths at equal
    # activities. G = I + (14 I - H)/64.
    Q, d = diagonal(50)
    positive(10**15*(d*(78*I-H)-64*Q))
    print('Laplacian, initial 63/64, tilted diagonal dominated')
    return J.astype(float)


def interference(codes, up, J, target):
    """Direct sign measurement on a single mask layer with erased work.

    Shift by ordered physical port directions. An optimal measurement for
    this layer is a control, not the proposed public orientation circuit.
    """
    rng = np.random.default_rng(5251)
    A = up+up.T
    for name, H in [('adjacency', A), ('Laplacian', np.diag(A.sum(0))-A)]:
        eig, vec = np.linalg.eigh(H)
        col = vec @ (vec[0]*np.exp(1j*eig*.76))
        # Rephase after the shift. The observable contracts along all
        # complementary pairs, and is zero on the rest (fair coin).
        absolute = np.abs(col)
        pair = absolute @ J @ absolute
        # Recover this coefficient from the complete table. Add a random
        # Hermitian contraction to test interference on the other labels.
        U, _ = np.linalg.qr(rng.normal(size=A.shape)+1j*rng.normal(size=A.shape))
        W = (U*rng.uniform(-1, 1, len(A))) @ U.conj().T
        for decoder in (J, (J+W)/2):
            tab = np.zeros(1 << max(codes).bit_length(), complex)
            for i, a in enumerate(codes):
                tab[np.bitwise_xor(a, codes)] += absolute[i]*decoder[i]*absolute
            expected = tab[codes[target]].real
            r = 1
            while r < len(tab):
                z = tab.reshape(-1, 2, r)
                lo, hi = z[:, 0].copy(), z[:, 1].copy()
                z[:, 0], z[:, 1] = lo+hi, lo-hi
                r *= 2
            signs = np.array([(-1)**parity(x & codes[target]) for x in range(r)])
            assert np.max(np.abs(tab.imag)) < 1e-12
            assert np.max(np.abs(tab)) < 1+1e-12
            score = np.mean(tab.real*signs)
            assert abs(score-expected) < 1e-12 and abs(score) <= pair+1e-12
            if decoder is J:
                assert abs(score-pair) < 1e-12
        print('one shift', name, 'unsigned path envelope', round(pair, 9),
              'mixed score', round(score, 9), 'top', round(absolute[target]**2, 9))


def connected():
    # Same six-leaf stars joined via vertices that have at most three
    # independent neighbors before the joining. The algorithm itself uses
    # no names of stars, leaves or centers.
    tabs = tables(3, [(1, 2, 3)], (2, 4))
    a, edges = graph(tabs)
    copies = 3
    n = len(a)
    m = copies*n
    rng = Random(147)
    links = [(n*j+1, n*j+n+1) for j in range(copies-1)]
    edges = [(i+j*n, k+j*n) for j in range(copies) for i, k in edges]+links
    lift = Lift(m, edges)
    perm = list(range(1, 1+lift.n))
    rng.shuffle(perm)
    rows = {canon(perm[abs(x)-1]*(-1 if x < 0 else 1) for x in c)
            for c in lift.rows}
    g, chart, _ = unpack(rows)
    assert len(g) == m and nx.is_connected(g)
    stars = []
    for x in g:
        for leaves in nx.find_cliques(nx.complement(g.subgraph(g[x]))):
            assert len(leaves) <= 6
            if len(leaves) == 6:
                stars.append((x, set(leaves)))
    active = set.union(*(v for _, v in stars))
    assert len(stars) == copies and len(active) == 6*copies
    assert not g.subgraph(active).size()
    assert all(active.intersection(g[c]) == l for c, l in stars)
    out = choose(chart(active), rows, [0]*(1+lift.n))
    assert out is not None
    print('connected', len(g), g.size(), 'sites', lift.n, 'rows', len(rows),
          'six-leaf stars', len(stars), 'union', len(active))


def public_tests(rows, chart, codes, dirs, target, rng, full):
    n = len(chart(set()))
    roots = len(set(a for a, _ in chart(set()).values()))
    print('sites, rows, base', n, len(rows), roots)
    for code in codes:
        basis = chart({i for i in range(len(dirs)) if code >> i & 1})
        for i, direction in enumerate(dirs):
            (a, x), (b, y) = (basis[j] for j in range(1, n+1)
                              if direction >> j & 1)
            assert a == b and x ^ y == (code >> i & 1)
    print('mode tests', len(codes)*len(dirs))
    active = {i for i in range(len(dirs)) if codes[target] >> i & 1}
    base, selected = chart(set()), chart(active)
    d = len(set(a for a, _ in selected.values()))
    q = 1 << (n+1).bit_length()
    assert d == 1055 and q == 4096
    first = None
    for m in (d+1, d, d-3):
        v = [rng.getrandbits(q-1) & ((1 << m)-1) for _ in range(n+1)]
        idle = choose(base, rows, v)
        hit = choose(selected, rows, v)
        print('width', m, 'idle hit', idle is not None, 'bracket hit', hit is not None)
        assert idle is None and (hit is None) == (m > d)
        if hit is not None and first is None:
            first = hit
    x = sum(b << i for i, b in enumerate(first[1:]))
    tag = (x << 1) | 1
    length = 1+n
    if full:
        field = Alphabet(n)
        t = n.bit_length()**2-1
        value, step = x, field.mul(x, x)
        for j in range(1, t):
            value = field.mul(value, step)
            tag |= value << (1+j*field.degree)
        length = 1+t*field.degree
    h = rng.getrandbits(length)
    replies = tuple(z ^ parity(tag & h) for z in range(2))
    shift = 0
    for j in range(1 << len(dirs)):
        gray = j ^ (j >> 1)
        if j:
            shift ^= dirs[(j & -j).bit_length()-1]
        for z, b in enumerate(replies):
            assert parity((h ^ shift) & tag) ^ z == b ^ parity(gray & codes[target])
    print('mask positions', length, 'ones', tag.bit_count(), 'polarities',
          replies, 'shift comparisons', 2 << len(dirs))


if __name__ == '__main__':
    random = Random(5251)
    printed = scrambled(random)
    graph_read, chart_read, _ = unpack(printed)
    assert not nx.is_bipartite(graph_read)
    shifts = directions(graph_read, chart_read)
    modes, R = matrices(graph_read)
    reached = push(R)
    J = check(modes, R, reached)
    interference(modes, R, J, reached)
    connected()
    public_tests(printed, chart_read, modes, shifts, reached, random,
                 '--tags' in sys.argv)
