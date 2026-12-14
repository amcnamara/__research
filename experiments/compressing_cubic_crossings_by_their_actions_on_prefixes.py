"""Charge the earlier heavy prefix without recording its syndrome.

The class recursion uses the guards and decoder alone. The small support,
projector and certainty tests below use exact enumeration or direct SVD.
"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
from math import sqrt
from random import Random
import sys

from fair_selector_mass_on_the_cubic_graph import cubic, linear, run


def low(j):
    return (1 << j) - 1


def live_mask(g, h):
    """The sites with some strictly decreasing path to a nonzero output."""
    assert len(g) == len(h) and all(not (r & low(i+1))
                                   for i, (r, _) in enumerate(g))
    live = 0
    for i, z in enumerate(h):
        if z or any((live >> k & 1) and (g[k][0] >> i & 1) for k in range(i)):
            live |= 1 << i
    return live


def automaton(g, h, limit=None):
    """All tapes, including arbitrary zero-amplitude controls."""
    m, live = len(g), live_mask(g, h)
    names = [set() for _ in range(m+1)]
    names[m].add(0)
    for i in reversed(range(m)):
        col = live & sum((g[k][0] >> i & 1) << k for k in range(i))
        for t in names[i+1]:
            base = t & low(i)
            names[i].add(base)
            if g[i][1] ^ (t >> i & 1):
                names[i].add(base ^ col)
            if limit is not None and len(names[i]) > limit:
                return None
    return names


def syndrome(g, j, flags):
    return sum((((r & flags & ~low(j)).bit_count()) & 1) << k
               for k, (r, _) in enumerate(g[:j]))


def contribution(g, h, i, t, a):
    y = v = 0
    for k in reversed(range(i)):
        r, d = g[k]
        if (a >> k & 1) and (d ^ (t >> k & 1) ^ ((r & y).bit_count() & 1)):
            v ^= h[k]
            y |= 1 << k
    return v


def check_profiles(g, h):
    names = automaton(g, h)
    live, m = live_mask(g, h), len(g)
    assert max(map(len, names)) >= 1
    # Compare *all* rows, with inactive permissions as hostile inputs.
    for j in range(m+1):
        table = {}
        for t in range(1 << j):
            row = tuple(contribution(g, h, j, t, a) for a in range(1 << j))
            assert table.setdefault(t & live, row) == row
        assert len(set(table.values())) == len(table)
        actual = {syndrome(g, j, run(g, z << j)[0]) & live for z in range(1 << (m-j))}
        assert names[j] == actual


def fixed_row(g, h, c, i, j, action, v, a, gap):
    flags = gap << i
    earlier = (action & low(i)) ^ syndrome(g, i, flags)
    return c ^ v ^ linear(h, flags) ^ contribution(g, h, i, earlier, a)


def census(g, h, c, graph, at, cap, eps, rows, stats):
    """at[i] contains prefix leverage, heavy totals per action and missed mass.
    rows is the actual nonzero measured source after filtering for the graph.
    """
    m, live, width = len(g), live_mask(g, h), max(map(len, automaton(g, h)))
    groups = defaultdict(dict)
    counts, by_name, by_cond = Counter(), Counter(), Counter()
    for z, x, y in rows:
        assert x == run(g, z)[0] and y == c ^ linear(h, x) and y in graph
        t = [syndrome(g, k, x) & live for k in range(m+1)]
        A = [linear(h, x & low(k)) in at[k][1][t[k]] for k in range(m)]
        B = [linear(h, x & ~low(k)) in at[k][2][t[k]] for k in range(m+1)]
        j = next(k for k in range(1, m+1) if B[k])
        i = max(k for k in range(j) if A[k])
        assert all(not A[k] and not B[k] for k in range(i+1, j))
        u, v = linear(h, x & low(i)), linear(h, x & ~low(j))
        counts[i, j] += 1
        by_name[i, j, t[i], t[j]] += 1
        by_cond[i, j, t[j], v] += 1
        if i+1 == j:
            col = syndrome(g, i, x & (1 << i))
            assert t[i] == (t[j] & low(i)) ^ (col & live)
        groups[i, j, t[j], v].setdefault(y, (u, t[i], (x & low(j)) >> i))
    for (i, j, action, v), bucket in groups.items():
        ell = at[i][0]
        gsize = j-i
        limit = 1.5*sqrt(1 << gsize)
        cover = defaultdict(set)
        masses = []
        for y, (u, t, gap) in bucket.items():
            mass = 0
            for a, w in ell.items():
                if contribution(g, h, i, t, a) == u:
                    assert fixed_row(g, h, c, i, j, action, v, a, gap) == y
                    cover[a].add(y)
                    mass += w
            assert mass > eps/2
            masses.append(mass)
        for a, labels in cover.items():
            def f(x):
                return fixed_row(g, h, c, i, j, action, v, a, x)
            base = f(0)
            cols = [f(1 << k) ^ base for k in range(gsize)]
            support = set()
            for mask in range(1 << gsize):
                y = f(mask)
                assert y == base ^ linear(cols, mask)
                support.add(y)
            assert labels <= support & graph and len(support & graph) <= limit
            stats["affine slices"] += 1
        charge = sum(ell[a]*len(S) for a, S in cover.items())
        assert abs(sum(masses)-charge) < 1e-8
        assert len(bucket)*eps/2 < charge <= cap*limit+1e-8
        if len({t for _, t, _ in bucket.values()}) > 1:
            stats["merged earlier names"] += 1
        if gsize > 1:
            stats["gapped groups"] += 1
    assert all(len(at[k][2]) <= width for k in range(m+1))
    # One distinct label per (i,j,later name), even if several v are available.
    aggregate = defaultdict(dict)
    for (i, j, t, v), bucket in groups.items():
        for y, (u, early, _) in bucket.items():
            aggregate[i, j, t].setdefault(y, (u, early, v))
    for (i, j, t), bucket in aggregate.items():
        ell = at[i][0]
        W = len(at[j][2][t])
        distinct = Counter()
        for a, w in ell.items():
            by_v = defaultdict(set)
            for y, (u, early, v) in bucket.items():
                if contribution(g, h, i, early, a) == u:
                    by_v[v].add(y)
            for subset in by_v.values():
                for y in subset:
                    distinct[y] += w
            pairs = Counter(y ^ z for subset in by_v.values()
                            for y in subset for z in subset if y != z)
            assert max(pairs.values(), default=0) <= 2 and len(pairs) < (1 << (j-i))
            n = sum(map(len, by_v.values()))
            assert n*n <= W*(n + sum(pairs.values()))
            stats["same-row pairs"] += sum(pairs.values())
        assert all(distinct[y] > eps/2 for y in bucket)
        assert eps/2*len(bucket) <= cap*(W + sqrt(2*W*(1 << (j-i)))) + 1e-8
    return counts, by_name, by_cond


def rank_one(k=4, all_live=False, extra=4, bridge=False):
    """Uniform independent controls except for the frozen old bits on bridge."""
    m = 2*k+extra
    g = [(1 << (k+extra+i), 0) for i in range(k)] + [(0, 1)]*(k+extra)
    h = [1 << i if all_live or i == 0 else 0 for i in range(k)]
    h += [1 << i for i in range(k+extra)]
    b = (k+extra)//2
    fixed = 0
    if bridge:
        assert k == 4 and all_live
        fixed, b, m = k, 4, 2*k+6
        g = [(1 << (k+2+i), 0) for i in range(k)] + [(0, 1)]*(k+6)
        # Only the prefix has access to the k transmitting flags in this decoder.
        h = [1 << i for i in range(k)] + [1, 2] + [0]*k + [16, 32, 64, 128]
    names = automaton(g, h)
    live = live_mask(g, h)
    graph, eps = cubic(b), F(3, 4)
    at, raw_changes = [], 0
    for j in range(m+1):
        ell = {a: F(1, 1 << max(j-fixed, 0))
               for a in range(low(min(fixed, j)), 1 << j, 1 << min(fixed, j))}
        raw, pooled = defaultdict(Counter), defaultdict(Counter)
        held = max(0, fixed-j)
        for s in range(low(held), 1 << (m-j), 1 << held):
            x = run(g, s << j)[0]
            t = syndrome(g, j, x)
            v = linear(h, x & ~low(j))
            raw[t][v] += 1
            pooled[t & live][v] += 1
        assert names[j] == set(pooled)
        def heavy(ctr):
            n = sum(ctr.values())
            return {y for y, w in ctr.items() if w > eps**2/8*n}
        right = {t: heavy(ctr) for t, ctr in pooled.items()}
        for t, ctr in raw.items():
            raw_changes += heavy(ctr) != right[t & live]
        left = {}
        for t in pooled:
            masses = Counter()
            for a, w in ell.items():
                masses[contribution(g, h, j, t, a)] += w
            left[t] = {y for y, w in masses.items() if w > eps/2}
        at.append((ell, left, right))
    good = []
    for z in range(low(fixed), 1 << m, 1 << fixed):
        x = run(g, z)[0]
        y = linear(h, x)
        if y in graph:
            good.append((z, x, y))
    stats = Counter()
    cuts, earlier, later = census(g, h, 0, graph, at, 1, eps, good, stats)
    print("rank one", m, all_live, fixed, list(map(len, names)), raw_changes,
          dict(cuts), len(earlier), len(later), stats)
    return cuts, earlier, later, stats, raw_changes


def spectra():
    import numpy as np
    import heavy_partial_sums_on_a_coherent_cubic_tape as parent
    parent.six()
    rng = Random(7342)
    counts, charges = Counter(), Counter()
    for n in range(18):
        m = 10
        if n < 2:
            g = [(1 << (i+6), 0) for i in range(4)] + [(0, 1)]*6
            h = [1, 0, 0, 0] + [1 << i for i in range(6)]
        else:
            g = [(rng.randrange(1 << (m-i-1)) << (i+1), 1) for i in range(m)]
            h = [0 if i%4 in (1, 2) else rng.randrange(64) for i in range(m)]
        psi = np.array([1+1j**(z.bit_count()+1)*(-1)**(z & 1)
                        for z in range(1 << m)], dtype=complex)
        psi /= np.linalg.norm(psi)
        live = live_mask(g, h)
        # One way to reuse the existing cut routine: eliminate invisible rows
        # only in the auxiliary calculation. Every real tape is scored below.
        reduced = [row if live >> i & 1 else (0, 1) for i, row in enumerate(g)]
        c, graph = n % 8, cubic(3)
        cap, eps = n % 3 + 1, .93
        all_z = range(len(psi))
        words = [run(g, z)[0] for z in all_z]
        aux = [run(reduced, z)[0] for z in all_z]
        assert all((x ^ d) & live == 0 for x, d in zip(words, aux))
        names = automaton(g, h)
        at = [({0: 1}, {0: {0}}, {0: set()})]
        for j in range(1, m):
            L, R, tail, _, _, _, _ = parent.cut(reduced, h, c, graph, psi, aux,
                                                  j, cap, eps, counts)
            mat = psi.reshape(-1, 1 << j).T
            U, D, V = np.linalg.svd(mat, full_matrices=False)
            r = min(cap, int((D > 1e-10).sum()))
            T = (U[:, :r]*D[:r]) @ V[:r]
            ell = dict(enumerate((abs(U[:, :r])**2).sum(axis=1)))
            mu = (abs(T)**2).sum(axis=0)
            assert set(R) == names[j] == set(L)
            pools = defaultdict(Counter)
            for s, w in enumerate(mu):
                x = words[s << j]
                t = syndrome(g, j, x) & live
                pools[t][linear(h, x & ~low(j))] += w
            for t, weights in pools.items():
                assert R[t] == {v for v, w in weights.items() if
                                w > sum(weights.values())*eps*eps/(8*cap)}
            assert abs(np.linalg.norm(mat-T)**2-tail) < 1e-9
            charges["positive tails"] += int(tail > 1e-8)
            at.append((ell, L, R))
        at.append(({}, {}, {0: {0}}))
        retained = [(z, x, c ^ linear(h, x)) for z, x in enumerate(words)
                    if c ^ linear(h, x) in graph and (z+n)%7 != 0 and abs(psi[z]) > 0]
        charges["retained"] += len(retained)
        census(g, h, c, graph, at, cap, eps, retained, charges)
    assert all(charges[key] for key in ("gapped groups", "retained", "positive tails"))
    print("18 measured tapes", charges, counts)


def main():
    rng = Random(834)
    for m in range(1, 7):
        for _ in range(12):
            check_profiles([(rng.randrange(1 << (m-i-1)) << (i+1), rng.randrange(2))
                            for i in range(m)], [rng.randrange(3) for _ in range(m)])
    # Indirect permission. Flipping the second syndrome changes the first
    # readout via the nonzero monomial z0*z1.
    g = [(2, 0), (4, 0), (0, 1)]
    assert live_mask(g, [1,0,0]) == 7
    assert [contribution(g, [1,0,0], 2, t, 3) for t in (0, 2)] == [0, 1]
    for k in (8, 60, 256):
        g = [(1 << (k+i), 0) for i in range(k)] + [(0, 1)]*k
        assert max(map(len, automaton(g, [1]+[0]*(2*k-1), 2))) == 2
        assert automaton(g, [1]*k+[0]*k, 32) is None
    print("72 full response checks, indirect control and 256 crossing permissions")
    assert rank_one(extra=2)[0] == {(5, 6): 128}
    assert rank_one(extra=2, all_live=True)[0] == {
        (2,3): 56, (1,3): 8, (3,4): 32, (1,4): 16, (2,4): 16}
    cuts, _, _, _, changed = rank_one()
    assert cuts == {(5, 8): 256} and changed == 78
    assert rank_one(all_live=True)[0] == {(4,5): 112, (3,5): 96, (1,5): 48}
    cuts, before, after, stats, _ = rank_one(all_live=True, bridge=True)
    assert cuts == {(5,11): 64} and len(before) == 16 and len(after) == 5
    assert stats["merged earlier names"] == 5
    if "--spectra" in sys.argv:
        spectra()


if __name__ == "__main__":
    main()
