"""A public singleton with a visible exact mode and an expensive approach.

Needs Python 3, NumPy, SymPy, NetworkX, and the imports of the switch reader.
The outer print uses selected histories. No dense row bank is simulated.
Numerical singular responses are diagnostic only. The growing obstruction
uses an exact interpolation, checked separately with rational coefficients.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product
from math import comb, prod, sqrt
from random import Random

import numpy as np
import sympy as sp

from recovering_the_public_checks_inside_a_scrambled_switch_graph import (
    Reader, canon, graph, parity, public_graph, tables,
)


def system(k, twist, compact=False):
    """Cyclic layers of size k with distinct successors. Mask twist flips names."""
    n = 4*k
    moves = [tuple(((i//k+1) % 4)*k+(i+j) % k for j in range(2)) for i in range(n)]
    rows = []
    var = [(-1 if twist >> i & 1 else 1)*(i+1) for i in range(n)]
    for i, (v, w) in enumerate(moves):
        rows.append((-var[i], var[v], var[w]))
        if not compact or i < k:
            for j in (v, w):
                for l in moves[j]:
                    rows.append((-var[i], -var[j], -var[l]))
    assert len({canon(c) for c in rows}) == len(rows)
    return moves, rows


def direct(reader):
    # A cheap positive comparison on the *same* hostile family. In the
    # compact print only the last layer has degree three, with no path test.
    x = 0
    for j in range(reader.n):
        b = 1 << j
        tests = [bool(t & b) for s, t in reader.clauses if s & b]
        assert len(tests) in (3, 7, 15)
        x |= b * ((2*sum(tests) > len(tests)) == (len(tests) == 3))
    assert reader.accepts(x)
    return x


def fourier(v):
    n = len(v)
    u = np.array(v, dtype=float if np.isrealobj(v) else complex)
    w = 1
    while w < n:
        a = u.reshape(-1, 2, w)
        b = a[:, 0]+a[:, 1]
        a[:, 1] = a[:, 0]-a[:, 1]
        a[:, 0] = b
        w *= 2
    return u/n


def energy(reader, theta=None):
    n = 1 << reader.n
    v = np.arange(n)
    h = np.zeros(n, dtype=float if theta is None else complex)
    for i, (a, b) in enumerate(reader.clauses):
        h += ((v & a) == b) * (1 if theta is None else theta[i])
    return h


def path():
    rng = Random(5251)
    for k in range(2, 6):
        n = 4*k
        _, src = system(k, rng.getrandbits(n))
        g, _ = public_graph(tables(n, src, []), rng)
        reader = Reader(g)
        t = direct(reader)
        h = energy(reader)
        assert (h == 0).sum() == 1 and h[t] == 0
        d = weights(n)
        hplus = 1/np.maximum(h, 1)
        hplus[t] = 0
        f = fourier(.75**h)
        x = fourier((h == 0).astype(float))*d[0]/d
        norms = (np.linalg.norm(x), np.linalg.norm(d[0]*f/d),
                 np.abs(f).sum(), np.abs(fourier(hplus)).sum())
        print("bits, endpoint, transient, Walsh and inverse l1",
              n, *(round(float(v), 6) for v in norms))
        assert np.abs(f).sum() > 1
        if k <= 3:
            z = np.array([rng.uniform(-.03, .2)+1j*rng.uniform(-1, 1)
                          for _ in reader.clauses])
            u = np.exp(-energy(reader, z))
            assert abs(fourier(abs(u)**2)).sum() <= abs(fourier(u)).sum()**2+1.e-12
            assert np.linalg.norm(fourier(u)/d)+1.e-12 >= abs(fourier(u)).sum()
        if k == 2:
            filters(h, t, d)


def filters(h, t, d):
    """Test the clean component after the measured bit and full uncomputation."""
    q = len(h)
    idx = np.arange(q)
    g = fourier(h)[idx[:, None] ^ idx[None, :]]*d[None, :]/d[:, None]
    e = np.eye(q)[0]
    hit = np.array([1-2*parity(i & t) for i in idx])/sqrt(q)
    v = d*hit*sqrt(q)
    assert np.linalg.norm(g.T @ v) < 1.e-10
    exact = v*v[0]
    print("exact idle to hit probability", round(float((hit@exact)**2), 10))
    # Singular response at polynomial clocks. Check both flags, residual work
    # and the polynomial-size correction certificate on the same G.
    scale = max(np.sum(abs(g), axis=0).max(), np.sum(abs(g), axis=1).max())
    l, sig, r = np.linalg.svd(g)
    assert sig[-1] < 1.e-10 and sig[-2] > 1.e-8
    phi = np.arcsin(np.clip(sig/scale, 0, 1))
    for p in (2, 64, 1024, 2**18):
        a = (np.sinc(p*phi/np.pi)/np.sinc(phi/np.pi))**2
        b = l @ (a*l[0])
        z = r[:-1].T @ (((a[:-1]-1)/sig[:-1])*l[0, :-1])
        assert np.linalg.norm(b-e-g@z) < 1.e-7 and np.linalg.norm(z) <= 4*p/scale
        probs = [b@b, (e-b)@(e-b), 2*(a*(1-a))@(l[0]**2)]
        assert abs(sum(probs)-1) < 1.e-12 and min(probs) >= -1.e-12
        print("time, clean yes, clean no, dirty, true clean hit", p,
              *(round(float(v), 10) for v in (*probs, (hit@b)**2)))


def crossing():
    """The simultaneous crossing calculation has rational slack.
    Enumerate all supports on a small directed graph with tied thresholds.
    Check the local coefficients independently of the support sweep.
    """
    total = tight = 0
    moves, _ = system(3, 0)
    assert Counter(j for p in moves for j in p) == {i: 2 for i in range(12)}
    # At the tied threshold a vertex in S may be high. Exterior vertices
    # can tie all the way up to 1/8. The necessary two-edge test is symbolic.
    for code in product(range(3), repeat=12):
        s = sum(x > 0 for x in code)
        if not s:
            continue
        e = sum(code[u]*code[v] > 0 for u in range(len(code)) for v in moves[u])
        if 4*e > 5*s:
            continue
        b = 0
        for u, (v, w) in enumerate(moves):
            if code[u] and min(code[v], code[w]) == 0:
                b += code[u] == 2 or max(code[v], code[w]) < 2
        assert s <= 24*b
        total += 1
        tight += 4*e == 5*s
    assert tight
    # All negated path terms vanish upon restriction to an out-star.
    h = [0, 1, 1, 1, 1, 1, 2, 2]
    for k in (2, 3):
        for compact in (True, False):
            moves, rows = system(k, 0, compact)
            for i, p in enumerate(moves):
                for x in range(8):
                    y = sum(((x >> j) & 1) << v for j, v in enumerate((i, *p)))
                    misses = sum(not any(((y >> (abs(a)-1)) & 1) == (a > 0)
                                         for a in c) for c in rows)
                    assert misses == h[x]
    u, v, w = sp.symbols("u v w")
    f = [1-u if x == 1 else (1-v*((x >> 1) & 1))*(1-w*((x >> 2) & 1))
         for x in range(8)]
    assert sp.expand(sum((1-2*parity(x & 6))*f[x] for x in range(8))
                     -2*v*w+u) == 0
    print("threshold colorings, density ties, star coefficient", total, tight, "verified")


def interpolation():
    # Energy classes 0,1,2. Here q is a signed weight, not a law.
    a, t, y = sp.symbols("a t y")
    t0 = sp.Rational(3, 4)
    e = [0, 1, 1, 1, 1, 1, 2, 2]
    q = [1-9*a/16]+[-a/2 if x in (1, 6, 7) else a/2 for x in range(1, 8)]
    vals = [sum(q[x]*(1-2*parity(x & s))*t**e[x] for x in range(8))
            for s in range(8)]
    assert sp.expand(vals[0]-(1-a*(t-t0)**2)) == 0
    for s in range(8):
        assert sp.expand(vals[s].subs(t, 1)-(1-a*(65 if s == 6 else 1)/16)) == 0
    # After expanding over the nonempty changed factors, a term with j
    # changes multiplies a^j by a polynomial in t of degree at most 2j−1.
    diffs = set(sp.cancel((g-vals[0])/(a*t)) for g in vals[1:])
    assert 0 not in diffs and all(sp.degree(d, t) <= 1 for d in diffs)
    cases = 0
    for k in range(1, 13):
        nodes = [F(1, 4)+F(3*i, 16*k) for i in range(k+1)]
        weights = [prod(b/(b-u) for b in nodes if b != u) for u in nodes]
        assert sum(map(abs, weights)) <= 13**k
        # Includes both endpoints and interior points of the signed integral.
        for w in (F(0), F(1, 144), F(1, 36)):
            v = sum(h*b/(b-w) for h, b in zip(weights, nodes))
            assert v == prod(b/(b-w) for b in nodes) >= 1
        moments = [sum(h*b**r for h, b in zip(weights, nodes)) for r in range(k+1)]
        assert moments == [1]+[0]*k
        for j in range(1, k+1):
            for i in range(2*j):
                # Symmetric average of a^j t^i at t0 ± y/√a.
                assert all(not comb(i, b)*moments[j-b//2] for b in range(0, i+1, 2))
                cases += 1
    # Independent symbolic expansion of small full shifted products. A
    # common factor divides out *after* subtracting the empty shift.
    b = sp.symbols("b", positive=True)
    for k in range(1, 5):
        for shifts in combinations_with_replacement(sorted(diffs, key=str), k):
            p = sp.cancel((prod(vals[0]+a*t*g for g in shifts)-vals[0]**k)/t)
            p = sp.expand(p.subs({t: t0+y/b, a: b**2}))
            terms = sp.Poly(sp.expand(p+p.subs(y, -y)), b).as_dict()
            assert all(2 <= d <= 2*k and d % 2 == 0 for d, in terms)
            cases += 1
    assert F(63, 64)**512 * 13 < 1
    print("nonempty shifts", sorted(map(str, diffs)), "rational cancellations", cases)


def print_check():
    from lifting_a_public_hash_to_four_site_switches import Lift
    from crossing_the_public_switches_under_fresh_clause_checks import unpack

    rng = Random(740053)
    _, clauses = system(2, 89, compact=True)
    tabs = tables(8, clauses, [])
    rec, edges = graph(tabs)
    lift = Lift(len(rec), edges)
    shuffle = list(range(1, lift.n+1))
    rng.shuffle(shuffle)
    pairs = sorted(min(tuple(sorted((shuffle[a-1], shuffle[a]))) for a in ring)
                   for ring in lift.ports)
    rows = {canon(shuffle[abs(x)-1]*(1 if x > 0 else -1) for x in c)
            for c in lift.rows}
    total = lift.n
    del lift, shuffle
    g, chart, _ = unpack(rows)
    r = Reader(g)
    assert r.n == 8 and len(r.tables) == len(tabs)
    answer = direct(r)
    assert [x for x in range(256) if r.accepts(x)] == [answer]
    full = r.read(answer)
    assert not g.subgraph(full).number_of_edges() and len(full) == len(tabs)
    modes = chart(full)
    colors = {cid: rng.getrandbits(1) for cid in sorted({a for a, s in modes.values()})}
    word = [1]+[colors[a] ^ b for a, b in (modes[i] for i in range(1, total+1))]
    assert all(any(word[abs(v)] == (v > 0) for v in row) for row in rows)
    # One actual activation slope per ring. The random higher power mask is
    # *not* tested by these selected first-power queries.
    data = bytearray(total//8+1)
    for j, v in enumerate(word):
        data[j//8] |= v << (j % 8)
    value = int.from_bytes(data, 'little')
    handles = [(1 << a) ^ (1 << b) for a, b in pairs]
    checks = [1+sum(handles[j] for j in tab) for tab in r.tables]
    assert all(parity(c & value) == 0 for c in checks)
    # Add a dead activation by changing the constant check.
    assert parity(1 & value)
    for s in range(256):
        mask = sum(handles[pair[1]] for j, pair in enumerate(r.unary) if s >> j & 1)
        for z in (0, 1):
            assert parity(mask & value) ^ z == parity(s & answer) ^ z
    print("physical sites, clauses, active rows, decoded word, signs",
          total, len(rows), len(checks), answer, 512)
    filters(energy(r), answer, weights(8))


def weights(n):
    a = np.array([n**(-2*i.bit_count()) + 2**(-n/2) for i in range(1 << n)])
    return a / np.linalg.norm(a)


if __name__ == "__main__":
    crossing()
    interpolation()
    path()
    print_check()
