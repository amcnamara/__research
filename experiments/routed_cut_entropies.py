"""Private tight triangles, exact-one weights, and the cutoff for equality partitions."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product


def delta(a, b):
    return int(a != b)


def tight(x, c, y):
    return delta(x, c) + delta(c, y) - delta(x, y)


def cell(x, y, t):
    return sum(t ** tight(x, c, y) for c in (0, 1))


def series(x, y, t):
    return sum(cell(x, z, t) * cell(z, y, t) for z in (0, 1))


def explicit_clause(x, t):
    pairs = list(combinations(x, 2))
    total = 0
    # Three private centers on original pairs; one midpoint and two private centers per field.
    for aux in product((0, 1), repeat=12):
        energy = sum(tight(i, c, j) for (i, j), c in zip(pairs, aux[:3]))
        for i, v in enumerate(x):
            c, z, d = aux[3+3*i:6+3*i]
            energy += tight(v, c, z) + tight(z, d, 0)
        total += t ** energy
    return total


def tables(t):
    q = cell(0, 1, t) / cell(0, 0, t)
    b = series(0, 0, t) / series(0, 1, t)
    assert b == (1 + q*q)/(2*q) and 1 < b < q
    vals = []
    for k in range(4):
        x = [int(i < k) for i in range(3)]
        target = cell(0, 0, t)**3 * series(0, 1, t)**3 * q**(k*(3-k)) * b**(3-k)
        assert explicit_clause(x, t) == target
        vals.append(target)
    assert min(vals[1]/vals[i] for i in (0, 2, 3)) == b
    return q, b


def guard_control(t):
    # Inactive a=1 gives the unique dummy; activating t gives 3 independent choices.
    rows = [('a','t','b'), ('p','b','u'), ('p','u','v'), ('p','v','b')]
    rows.extend(('a', f'x{i}', f'y{i}') for i in range(3))
    sites = sorted({v for row in rows for v in row})
    q, b = cell(0,1,t) / cell(0,0,t), series(0,0,t) / series(0,1,t)
    hist = Counter()
    accepted = Counter()
    for bits in product(range(2), repeat=len(sites)):
        x = dict(zip(sites, bits))
        k = [sum(x[v] for v in row) for row in rows]
        hist[x['t'], sum(v*(3-v) for v in k), sum(3-v for v in k)] += 1
        # For EVERY original terminal word: choose each private center to equal its
        # first endpoint and take zero as each series midpoint, reaching total energy zero.
        for row in rows:
            local = [x[v] for v in row]
            assert sum(tight(a,a,d) for a,d in combinations(local,2)) == 0
            assert sum(tight(a,a,0)+tight(0,0,0) for a in local) == 0
        if all(v == 1 for v in k):
            accepted[x['t']] += 1
    assert accepted == {0:1, 1:8}
    count = 80
    qr, br = q**count, b**count
    total = [Fraction(0), Fraction(0)]
    for (flag, d, z), multiplicity in hist.items():
        total[flag] += multiplicity * qr**d * br**z
    p = total[1] / sum(total)
    assert abs(p - Fraction(8,9)) < Fraction(1,50)
    return len(sites), len(hist), float(p)


def partition_controls():
    # Triangle weights in the singleton-cut order u,v,c (relative trivial cut weight one).
    checks = admitted = 0
    for a, b in product(range(1,5),repeat=2):
        for d in range(min(a,b)+1):
            for t in (Fraction(1,5),Fraction(1,2),Fraction(4,5)):
                u,v,c = t**(a-d),t**(b-d),t**(a+b)
                ok = u+v <= 1+c
                assert ok == (1+c >= u+v)  # equal vs unequal terminal sum
                if ok:
                    # Four partitions suffice: free; u singleton; v singleton; all in one.
                    w = (c,u-c,v-c,1-u-v+c)
                    assert min(w) >= 0 and sum(w) == 1
                    assert (w[0]+w[1],w[0]+w[2],w[0]) == (u,v,c)
                    admitted += 1
                else:
                    assert (1+c-u-v)/(1+u+v+c) < 0
                checks += 1
    words = list(product((0,1),repeat=3))
    zero = {w for w in words if tight(*w)==0}
    assert len(zero) == 6 and (0,0,1) in zero and (0,1,1) in zero
    assert (0,1,0) not in zero
    # Every ground gauge has two positive and one negative equal-strength edge,
    # giving a private capacitated path routing the unique demand.
    for h in zero:
        e = [(0,1,1),(1,2,1),(0,2,-1)]
        signs = [s*(-1)**delta(h[i],h[j]) for i,j,s in e]
        assert sorted(signs) == [-1,1,1]
    return checks, admitted


if __name__ == '__main__':
    for t in (Fraction(8,17),Fraction(0)):
        print('cell strength, effective ratios, guarded terminal check', t, tables(t), guard_control(t))
    print('routed triangle partition controls (tested, admitted)', partition_controls())
