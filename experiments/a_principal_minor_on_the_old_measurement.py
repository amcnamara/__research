"""Proper signed miniature and finite sign checks for r1880, December 17.

The small graph tests identities, not the expander estimate. Uses only
the Python standard library. The Gaussian integer checks have small
integral real and imaginary coordinates throughout.
"""
from functools import lru_cache
from itertools import combinations, product
from math import prod
from random import Random


def pf(a):
    @lru_cache(None)
    def entry(indices):
        if not indices:
            return 1
        i, *tail = indices
        return sum((-1)**j * a[i][k] * entry(tuple(tail[:j]+tail[j+1:]))
                   for j, k in enumerate(tail))
    return entry(tuple(range(len(a))))


def block(p, q, w):
    return ([row+u for row, u in zip(p, w, strict=True)] +
            [[-r[j] for r in w]+row for j, row in enumerate(q)])


def rows(rng, m, n):
    return [[rng.randrange(-1, 2) + 1j*rng.randrange(-1, 2)
             for _ in range(n)] for _ in range(m)]


def skew(rng, n):
    a = rows(rng, n, n)
    return [[a[i][j]-a[j][i] for j in range(n)] for i in range(n)]


def restrict(a, s):
    return [[a[i][j] for j in s] for i in s]


def coupled(u, v, s):
    return [[sum(x*y*z for x, y, z in zip(a, b, s, strict=True))
             for b in v] for a in u]


def star(a, c=1):
    return [[c*x.conjugate() for x in row] for row in a]


def border(p, u, cols):
    k = len(cols)
    t = [[row[j] for j in cols] for row in u]
    return (-1)**(k*(k-1)//2) * pf(block(p, [[0]*k for _ in cols], t))


def doubled(rng):
    checks = 0
    for m, n, r in product(range(6), range(6), range(5)):
        p, q = skew(rng, m), skew(rng, n)
        u, v = rows(rng, m, r), rows(rng, n, r)
        s = [rng.randrange(1, 4) for _ in range(r)]
        pair = norm = 0
        for k in range(r+1):
            for a in combinations(range(r), k):
                x, y = border(p, u, a), border(q, v, a)
                weight = prod(s[j] for j in a)
                pair += (-1)**(k*(k-1)//2) * weight * x*y
                norm += weight * x*x.conjugate()
        assert pair == pf(block(p, q, coupled(u, v, s)))
        gram = pf(block(p, star(p, -1), coupled(u, star(u), s)))
        assert gram == (-1)**(m*(m-1)//2) * norm
        checks += 1
    return checks


def det(a):
    if not a:
        return 1
    return sum((-1)**j * v * det([r[:j]+r[j+1:] for r in a[1:]])
               for j, v in enumerate(a[0]))


def minor_tests(rng):
    a = [[0.5, 0.5], [0, 0.5]]
    # Left chosen fairly, right always. Leakage is directional.
    assert abs(a[1][0])**2/2 == 0 and abs(a[0][1])**2/2 == 1/8
    trials = 0
    for n in range(1, 7):
        a = rows(rng, n, n)
        rows0 = [[0]*n for _ in range(n)]
        both = block(rows0, rows0, a)
        z = [rng.choice([-1, 1]) for _ in a]
        total = 0
        for bits in product(range(2), repeat=n):
            s = [i for i, b in enumerate(bits) if b]
            ordered = [j for i in s for j in (i, n+i)]
            principal = det(restrict(a, s))
            assert pf(restrict(both, ordered)) == principal
            total += principal * prod(z[i] for i in s)
            trials += 1
        assert total == det([[z[i]*x + (i == j) for j, x in enumerate(r)]
                             for i, r in enumerate(a)])
    return trials


def setup(seed):
    rng = Random(seed)
    names = list(range(1, 17))
    rng.shuffle(names)
    names = [i*rng.choice([-1, 1]) for i in names]
    d0, d1, d2, g, a, s, b, t, *flags = names
    data = [a, s, b, t]
    pads = [d0, d1, d2]
    cnf = set()
    rules = []

    def clause(*lits):
        assert len(set(map(abs, lits))) == 3
        row = tuple(sorted(lits, key=abs))
        cnf.add(row)
        return row

    def pay(row, cube, prefix=False):
        condition = {abs(i)-1: int(i > 0) for i in cube}
        assert all(condition[abs(i)-1] == int(i < 0) for i in row)
        rules.append((row, condition, prefix))

    pad_ok = [-i for i in pads]
    for bits in product([-1, 1], repeat=3):
        if max(bits) > 0:
            cube = [u*i for u, i in zip(bits, pads)]
            pay(clause(*(-i for i in cube)), cube)

    good = pad_ok + [-g]
    for x in data:
        bad = clause(g, -x, d0)
        clause(g, -x, -d0)
        pay(bad, good+[x])
        good.append(-x)
    good_values = set(good)
    for offset, inputs in ((0, data[:2]), (4, data[2:])):
        for j in range(4):
            f = flags[j + offset]
            u, v = [i if (j >> k) & 1 else -i for k, i in enumerate(inputs)]
            both = clause(-u, -v, f)
            for x in (u, v):
                clause(-f, x, d0)
                clause(-f, x, -d0)
            if u in good_values and v in good_values:
                pay(both, good+[-f])
                good.append(f)
            else:
                lit = v if u in good_values else u
                pay(clause(-f, lit, d0), good+[f])
                good.append(-f)
    pay(clause(-g, -a, -b), pad_ok + [g, a, b])
    for i in (-1, 1):
        pay(clause(-g, -i*s, i*t), pad_ok + [g, i*s, -i*t], 1)
    for j, k in product(range(4), repeat=2):
        f, w = flags[j], flags[4+k]
        if ((j & k) ^ (j >> 1) ^ (k >> 1)) & 1:
            continue
        # Three charges 0,0,1 on z=ab, e=s+t and z+e.
        forbidden = clause(-g, -f, -w)
        prefix = 2
        u, v, r, h = actual = [x if i >> k0 & 1 else -x
                                for i, pair in ((j, data[:2]), (k, data[2:]))
                                for k0, x in enumerate(pair)]
        cube = pad_ok + [g] + actual
        pay(clause(-u, -v, f), cube+[-f], prefix)
        pay(clause(-r, -h, w), cube+[f, -w], prefix)
        pay(forbidden, cube+[f, w], prefix)
    clauses = list(cnf)
    rng.shuffle(clauses)
    return clauses, rules, data

def signs(data, prefix, y):
    if not prefix:
        return 1
    u, v, w, r = [((y >> (abs(i)-1)) & 1) ^ int(i < 0) for i in data]
    value = 1j**u * 1j**w * (-1j)**(u ^ w)
    if prefix == 2:
        value *= (-1)**(v+r)
    assert value == (-1)**(u*w + (v+r)*(prefix == 2))
    return int(value.real)


def word(expected):
    return sum(v << j for j, v in expected.items())


def test(seed):
    rows_, rules, data = setup(seed)
    full = (1 << 16)-1
    active = []
    for row, condition, prefix in rules:
        assert row in rows_
        mask = sum(1 << j for j in condition)
        active.append((mask, word(condition), prefix))
    violation = [(sum(1 << (abs(i)-1) for i in row),
                  sum(1 << (abs(i)-1) for i in row if i < 0))
                 for row in rows_]
    yes, cancellations = [], 0
    for y in range(full+1):
        terms = [signs(data, p, y) for m, v, p in active if y & m == v]
        ok = all(y & m != v for m, v in violation)
        assert 1 - sum(terms) == int(ok)
        if -1 in terms:
            cancellations += 1
        if ok:
            yes.append(y)
    assert len(yes) == 1 and cancellations == 512
    rng = Random(seed)
    for index in range(257):
        mask = rng.randrange(full+1) if index else 0
        answer = int(mask == 0) << 16
        for m, v, p in active:
            need = [abs(i)-1 for i in data if m >> (abs(i)-1) & 1 == 0] if p else []
            opened = m + sum(1 << i for i in need)
            if mask & ~opened:
                continue
            for choices in product(range(2), repeat=len(need)):
                y = v + sum(j << i for i, j in zip(need, choices))
                answer -= (signs(data, p, y) * (-1)**((y & mask).bit_count())
                           * (1 << (16-opened.bit_count())))
        assert answer == (-1)**((yes[0] & mask).bit_count())
    return len(rows_), len(rules), yes[0], cancellations


if __name__ == "__main__":
    rand = Random(1880)
    print("doubled", doubled(rand), "principal", minor_tests(rand))
    for trial in (37, 38):
        print("signed", trial, test(trial))
