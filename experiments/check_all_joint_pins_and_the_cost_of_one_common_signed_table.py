"""An independent all-unit signed table for the two overlapping constraints."""
from collections import Counter, defaultdict
from itertools import product
from fractions import Fraction
from math import prod
from functools import lru_cache
from check_signed_joint_pins_on_five_parallel_planes import circuit, formula
from random import Random

P = 7
ALL = 31
factors = {0: (), 1: (7,), 2: (28,), 3: (7, 28)}
# A finite sign certificate. Bit 1 denotes +1. Only the exact sums below are trusted.
witness = 0x719cbcc64674af1ac1f1591d3a6365a49d35557074d71a558ad1e53a4d4d6


def sign(x):
    return -1 if x % 2 else 1


def select(w, mask):
    return tuple(x for i, x in enumerate(w) if mask >> i & 1)


def vertices(F):
    return (7 if F & 1 else 0) | (28 if F & 2 else 0)


@lru_cache(None)
def closure(s):
    def score(f): return 2*(vertices(f) & ~s).bit_count()-3*f.bit_count()
    best = [u for u in factors if score(u) == min(map(score, factors))]
    large, = (f for f in best if all(x & f == x for x in best))
    return large, s | vertices(large), len(best)


def table():
    rows = [r for r in product(range(P), repeat=3) if (sum(r)+2) % P < 5]
    law = {r: (1 if witness >> i & 1 else -1) for i, r in enumerate(rows)}
    for i in range(3):
        for x, y in product(range(P), repeat=2):
            hits = [law[w] for w in law if w[i] == x and w[(i+1) % 3] == y]
            assert len(hits) == 5 and sum(hits) == sign(x)*sign(y)
    return law


def project(records, mask):
    result = defaultdict(lambda: [0, 0])
    for w, v in records.items():
        pair = result[select(w, mask)]
        pair[0] += 1
        pair[1] += v
    return dict(result)


def pilot():
    law = table()
    joint = {w: law[w[:3]]*law[w[2:]]*sign(w[2]) for w in product(range(P), repeat=5)
             if w[:3] in law and w[2:] in law}
    assert len(joint) == 8575 and sum(joint.values()) == 1
    print("ties", [(s, closure(s)) for s in range(32) if closure(s)[2] > 1])
    for s in range(32):
        f, u, _ = closure(s)
        raw = project(joint, u)
        assert {a for a, b in raw.values()} == {len(joint)//len(raw)}
        assert {b for a, b in raw.values()} <= {-1, 1}
        if s in (4, 17):
            d = next(k for k in raw if raw[k][1] == -1 and (s != 17 or k[2] & 1))
            print(s, 'negative event', d, raw[d])
            group = {x: -v for x, v in joint.items() if select(x, u) == d}
            assert sum(group.values()) == 1
            for t in range(32):
                check = project(group, t)
                assert sum(y for x, y in check.values()) == 1
    return law, joint


def pack(w, mask):
    return sum(a << (3*i) for i, a in enumerate(w) if mask >> i & 1)


def hist(law, key):
    result = defaultdict(lambda: [0, 0])
    for x, w in law.items():
        row = result[x & key]
        row[0] += 1
        row[1] += w
    return result


def joint_checks():
    q, full = pilot()
    full = {pack(x, 31): v for x, v in full.items()}
    view = {s: pack([7]*5, s) for s in range(32)}

    @lru_cache(None)
    def local(U):
        F, W, _ = closure(U)
        assert U == W
        kernel = {}
        for z in product(*(range(P) if U >> i & 1 else (0,) for i in range(5))):
            w = prod(sign(x) for x in select(z, W))
            for mask in factors[F]:
                r = select(z, mask)
                w *= q.get(r, 0)*prod(sign(t) for t in r)
            if w:
                kernel[pack(z, W)] = w
        assert len(kernel) == P**(W.bit_count()-F.bit_count())*5**F.bit_count()
        assert sum(kernel.values()) == 1
        return kernel

    @lru_cache(None)
    def compare(U, V):
        # All U-records simultaneously projected from V, including each full
        # pin event. Only rational numerators scale with the number of free sites.
        kernel = local(V)
        assert U & V == U
        a = hist(kernel, view[U])
        b = hist(full, view[U])
        assert a.keys() == b.keys()
        for z, (n, f) in a.items():
            count, g = b[z]
            assert count*len(kernel) == n*len(full) and f == g
        return len(b)

    simulations = 0
    negative = 0
    total = 0
    tied = []
    for s in range(32):
        f, W, tie = closure(s)
        if tie > 1:
            tied.append(s)
        at = local(W)
        negative += sum(w < 0 for w in at.values())
        total += len(at)
        compare(W, W)
        for t in range(32):
            F, V, _ = closure(s | t)
            assert f & F == f and W & V == W
            # Since the pin marginals are positive and signed units, the same
            # denominators normalize every t after fixing any d on W.
            simulations += compare(W | t, V)
    assert tied == [9, 10, 17, 18]
    assert local(31) == full
    first = pack((0, 0, 1, 0, 0), 31)
    assert first & view[17] == 0 and full[first] == -1 and full[0] == 1
    assert (total, negative, simulations) == (156346, 78157, 5926068)
    print('pin supports with multiplicity, negative, event and observation pairs', total, negative, simulations)


def nonexpanding():
    A = circuit(47)
    # Every ten rows independent by modular pivots, all eleven sum to zero.
    assert all(sum(r.get(i, 0) for r in A) % 47 == 0 for i in range(10))
    for skip in range(11):
        rows = [[r.get(i, 0) for i in range(10)] for j, r in enumerate(A) if j != skip]
        for i in range(10):
            q = next(j for j in range(i, 10) if rows[j][i])
            rows[q], rows[i] = rows[i], rows[q]
            t = pow(rows[i][i], -1, 47)
            for j in range(i+1, 10):
                rows[j] = [(y-t*rows[j][i]*x) % 47 for x, y in zip(rows[i], rows[j])]
    ways = Counter({0: 1})
    for _ in A:
        ways = Counter({s: sum(ways[(s+t) % 47] for t in range(-2, 3)) for s in range(47)})
    assert ways[0] == 4091495 and ways[23] == 0
    mass = Fraction(ways[0]*47, 5**11)
    assert mass == Fraction(38460053, 9765625)
    print('unscaled all-edge masses', mass, 0)


def physical(q, f):
    # Recover the validation map from the published random seed. This is a
    # check of signed literal positions, not a proposed blind inference method.
    rng = Random(123)
    names = rng.sample(range(1, 914), 913)

    def take():
        return names.pop()*rng.choice((-1, 1))
    for _ in range(3):
        take()
    w = [rng.randrange(47) for _ in range(10)]
    groups = [[take() for _ in range(47)] for _ in range(10)]
    axes = circuit(47)[0]
    i, j, k = axes
    a, b, c = axes.values()
    for changed in (False, True):
        source, _, _ = formula(circuit(47), 47, 123, changed)
        assert len(source) == 1031825
        # Translate the third coordinate by the changed target only.
        charts = [{lit: (scale*(v-w[site])-shift) % 47 for v, lit in enumerate(groups[site])}
                  for site, scale, shift in ((i, a, 0), (j, b, 0), (k, c, 23*changed))]
        owner = {lit: t for t, chart in enumerate(charts) for lit in chart}
        banned = set()
        ends = []
        for row in source:
            if all(-x in owner for x in row):
                col = sorted((owner[-x], charts[owner[-x]][-x]) for x in row)
                if [t for t, _ in col] == [0, 1, 2]:
                    banned.add(tuple(v for _, v in col))
            pair = sorted(x for x in row if x in charts[0])
            if len(pair) == 2:
                helper, = (x for x in row if x not in pair)
                ends.append((helper, [charts[0][x] for x in pair]))
        assert len(banned)+len(q) == 47**3 and banned.isdisjoint(q)
        assert len(ends) == 2
        # If the helper literal at an end is false, one of its two endpoint
        # letters occurs. The signed mass cannot be a unit.
        for helper, digits in sorted(ends):
            atom = sum(v for (x, y, z), v in q.items() if x in digits)
            assert atom == sum(f(x) for x in digits) in (-2, 0, 2)
            # Conditional on a particular preimage, a projected marginal
            # is exactly the other singleton. Check all coefficients.
            joint = Counter()
            for (x, y, z), v in q.items():
                if x in digits:
                    joint[x, y] += v*f(x)
            assert joint == {(x, y): f(y) for x in digits for y in range(47)}
            print('print, signed helper, digits, mass', int(changed), helper, digits, atom)
        del source


def order47():
    p = 47
    # The first edge of the signed circuit in normalized coordinates.
    coeff = tuple(circuit(p)[0].values())
    assert coeff == (13, 33, 11)
    U = range(12, 35)
    def f(x): return 1 if x < 24 else -1
    def g(z): return -1 if -z % p in U else 1
    domains = [range(p)]*3
    xy = sum(f(x)*f(y) for x, y in product(range(p), repeat=2) if (x+y) % p in U)
    zsum = sum(g(z) for z in range(p) if -z % p in U)
    disagree = Counter()
    for x, y, z in product(*domains):
        r = (x+y+z+2) % p
        if r < 5 and ((x+y) % p in U) != (-z % p in U):
            disagree[r] += 1
    assert (xy, zsum) == (553, -23) and xy-zsum > sum(disagree.values()) == 564
    print('edge, two sums and mismatch profile', coeff, xy, zsum, disagree)
    # Independent upward sweep, opposite to the archived elimination. A
    # wrapped increment from a forbidden sum lands in an allowed layer.
    q = {(x, y, z): f(x)*f(y)*g(z) for x, y, z in product(*domains)}
    for r in range(5, p):
        for x, y in product(range(p), repeat=2):
            z = (r-2-x-y) % p
            weight = q.pop((x, y, z))
            for m in range(1, 8):
                point = tuple((v+(m >> i & 1)) % p for i, v in enumerate((x, y, z)))
                q[point] -= weight*sign(m.bit_count())
    assert len(q) == 5*p*p and all((sum(t)+2) % p < 5 for t in q)

    def pairs(q):
        out = Counter()
        for r, val in q.items():
            for i in range(3):
                out[i, r[i], r[(i+1) % 3]] += val
        return out
    singleton = [f, f, g]
    goal = {(i, x, y): singleton[i](x)*singleton[(i+1) % 3](y)
            for i in range(3) for x, y in product(range(p), repeat=2)}
    assert pairs(q) == goal and sum(q.values()) == 1
    big = max(q, key=lambda z: abs(q[z]))
    v = q[big]
    assert abs(v) >= 2
    for moves in product((-1, 1), repeat=3):
        box = {tuple((a+b*d) % p for a, b, d in zip(big, offset, moves)): sign(sum(offset))
               for offset in product((0, 1), repeat=3)}
        if box.keys() <= q.keys():
            break
    else:
        raise AssertionError('no allowed cube')
    for row, w in box.items():
        q[row] += (1-v)*w
    assert q[big] == 1 and pairs(q) == goal and sum(q.values()) == 1
    print('adjusted atom, before and after', big, v, q[big])
    physical(q, f)


if __name__ == '__main__':
    joint_checks()
    nonexpanding()
    order47()
