"""Independent power expansion on full tensor kernels and reverse mass comparisons."""

from itertools import product, combinations_with_replacement
from collections import Counter
from functools import reduce
from operator import xor
from fractions import Fraction as Q
from math import isqrt

from reading_a_public_pair_from_counts_on_incident_lines import AffineDecoder, point_set
from near_uniform_protected_syndromes_by_affine_sampling import Field


def basis(words):
    rows = {}
    for i, w in enumerate(words):
        tag = 1 << i
        while w:
            bit = w.bit_length()-1
            if bit not in rows:
                rows[bit] = w, tag
                break
            vec, t = rows[bit]
            w ^= vec
            tag ^= t
    return rows


def coordinates(rows, w):
    tag = 0
    while w:
        entry = rows.get(w.bit_length()-1)
        if not entry:
            return None
        vec, t = entry
        w ^= vec
        tag ^= t
    return tag


def kernel(width, checks):
    rows = basis(checks)
    for x in range(width):
        if x in rows:
            continue
        word = 1 << x
        for i, (v, _) in sorted(rows.items()):
            if (word & v).bit_count() % 2:
                word |= 1 << i
        yield word


def subspace(words):
    a = [0]
    for w in words:
        a += [v ^ w for v in a]
    return a


def binary(s):
    return sum(1 << (2*i+b) for i, b in enumerate(s))


class Law:
    def __init__(self, j, sizes, conflicts):
        self.n = sum(sizes)
        self.j = j
        self.blocks = [tuple(range(sum(sizes[:t]), sum(sizes[:t+1]))) for t in range(len(sizes))]
        forbidden = set(conflicts)
        for block in self.blocks:
            forbidden.update((x, y) for x in block for y in block if x < y)
        self.masks = [1 << x | 1 << y for x, y in forbidden]

        def masks(k):
            return [sum(1 << x for x in set(ids)) for ids in combinations_with_replacement(range(self.n), k)]
        self.cells = masks(j)
        indices = {ids: i for i, ids in enumerate(combinations_with_replacement(range(self.n), j))}
        self.cols = [tuple(indices[tuple(sorted(prefix+(x,)))] for x in range(self.n))
                     for prefix in combinations_with_replacement(range(self.n), j-1)]
        self.checks = [1 << i for i, c in enumerate(self.cells) if any(c & w == w for w in self.masks)]
        for col in self.cols:
            totals = [sum(1 << col[x] for x in block) for block in self.blocks]
            self.checks.extend(a ^ totals[0] for a in totals[1:])
        choices = (sum(1 << x for x in s) for s in product(*self.blocks))
        self.legal = [w for w in choices if all(w & c != c for c in self.masks)]
        self.powers = {v: self.power(v) for v in self.legal}
        self.all_basis = basis(self.powers.values())

    def power(self, v):
        return sum(1 << i for i, c in enumerate(self.cells) if v & c == c)

    def inspect(self, t):
        assert all((t & v).bit_count() % 2 == 0 for v in self.checks)
        cols = [sum((t >> x & 1) << k for k, x in enumerate(col)) for col in self.cols]
        rows = basis(cols)
        inside = [w for w in self.legal if coordinates(rows, w) is not None]
        b = basis(self.powers[w] for w in inside)
        coeff = coordinates(b, t)
        tau = sum(1 << x for x in self.blocks[0])
        active = any((tau & v).bit_count() % 2 for v in cols)
        normalized = sum((t >> x) & 1 for x, c in enumerate(self.cells) if c & ~tau == 0) % 2
        if len(rows) < self.j or len(rows) == self.j and normalized:
            assert active and len(inside) == len(b) <= 1 << (len(rows)-1)
            assert coeff is not None
            answer = reduce(xor, (self.powers[w] for i, w in enumerate(inside) if coeff >> i & 1), 0)
            assert t == answer
        return len(rows), active, coeff is not None, coordinates(self.all_basis, t) is not None


def exhaustive():
    for j, sizes, conflicts in [(2, [2, 2, 2], [(1, 3)]), (3, [2, 2, 2], [(1, 3), (0, 2)]),
                                (3, [3, 2, 2], [(0, 3), (1, 6)]), (4, [3, 2, 2], [(0, 3), (1, 6)]),
                                (5, [3, 2, 2], [(0, 3), (1, 6)]), (11, [2, 2], [(1, 3)]), (12, [2, 2], [(1, 3)])]:
        law = Law(j, sizes, conflicts)
        words = subspace(kernel(len(law.cells), law.checks))
        hist = Counter(law.inspect(v) for v in words if v)
        stops = sum(c for (r, *_), c in hist.items() if r < j)
        print("order, blocks, total, rank less than order", j, sizes, len(words)-1, stops)
        if j in (11, 12):
            t = reduce(xor, law.powers.values())
            assert reduce(xor, law.legal) == binary((1, 1))
            assert law.inspect(t) == (3, True, True, True)


def hostile():
    for j in range(2, 6):
        law = Law(j, [2]*(j+1), [(0, 2), (1, 3)])
        t = reduce(xor, (law.power(binary((1, 1)+x)) for x in product((0, 1), repeat=j-1)))
        upgraded = t ^ law.powers[law.legal[0]]
        assert law.inspect(upgraded) == (j+1, True, False, False)
        print("boundary", j, law.inspect(t))
        assert law.inspect(t) == (j, True, False, False)


B = Q(63, 128)
CASES = ((Q(1, 4), Q(1, 250000), Q(2, 5)), (Q(9, 25), Q(1, 10**8), Q(12, 25)))


def backward(y, n, upper=False):
    # Lower endpoint of the inverse of x+(16/125)*sqrt(x*(1-x)).
    # The quadratic below has exactly one root between 0 and y.
    unit = 10**12
    for _ in range(n):
        assert 0 < y < 1
        base = y.numerator*unit
        den = y.denominator

        def below(v):
            return den*v < base and (125*(base-den*v))**2 > (16*den)**2*v*(unit-v)
        lo, hi = 0, unit
        while hi-lo > 1:
            mid = (lo+hi)//2
            if below(mid):
                lo = mid
            else:
                hi = mid
        assert below(lo) and not below(hi)
        y = Q(hi if upper else lo, unit)
    return y


def planes(j, r):
    ambient = 2**(r-1)
    count = (ambient-1)*(ambient-2)//6
    return 2*B*(1-count*Q(11, 42)**(j-1))


def prior(j, r):
    return 2*B-(2**(r-1)-1)*Q(65, 126)**(j-1)


def path():
    m = 649
    floor = Q(99, 200)
    assert Q(65536-m+1, 2*65536) > floor
    starts = []
    cost = Q(272, 10000)
    price = Q(3, 10)
    for density, eps, cut in CASES:
        root = Q(isqrt(eps.numerator), isqrt(eps.denominator))
        assert root**2 == eps and cut+root < floor
        mass = density*(1-density)/(m*(cut-density)**2)
        loss = eps/(m*(floor-cut-root)*B**19)
        assert mass+price*loss < cost
        starts.append((mass, loss))
        print("upper mass and loss", density, mass, float(loss))
    assert price > B**19
    for surplus, lower, target in ((9, prior, Q(98, 100)), (3, planes, Q(978, 1000))):
        pay = cost
        min_initial = 1
        for j in range(20, 1, -1):
            cap = max(1, j-surplus)
            assert cap < j and lower(j, cap) > target
            bounds = starts if j == 20 else [(pay, pay*B**(20-j)/price)]
            for a, miss in bounds:
                must = backward(target-miss, j-1)
                assert a < must
                min_initial = min(min_initial, must-a)
            pay /= 2*B*(1-Q(1, 1 << (cap+1)))
        assert pay < 2*B
        assert min_initial > (Q(119,100000) if surplus == 9 else Q(54,100000))
        print("buffer, terminal cost, min excess required", surplus, float(pay), float(min_initial))
    # At rank eighteen the new test alone no longer proves the first cap.
    a, miss = starts[0]
    assert a > backward(planes(20, 18)-miss, 19, upper=True)


def repeated_slots():
    # Shape-only incidence check. The field table is supported on point 1.
    q, m = 16, 5
    decoder = AffineDecoder.printed(q, 1, 1, m)
    lines = list(decoder.lines())
    field = decoder.field
    raw = field.word(1, m, lambda x: int(x == (1,)))
    n = q*q
    prices = [sum(raw[i:i+n]) for i in range(0, len(raw), n)]
    for alpha in range(m):
        for beta in range(alpha):
            assert len({(a[alpha], a[beta]) for a in lines}) == n
    assert sum(len(set(a)) == 1 for a in lines) == q
    for density, _, cut in CASES:
        target = int(80*n*cut)-2*n
        counts = prices.copy()
        special = lines.index((0,)*m)
        assert prices[special] == 0
        counts[special] = n
        remaining = target-sum(v for a, v in zip(lines, counts) if 0 in a and len(set(a)) > 1)
        for j, a in enumerate(lines):
            if 0 in a and len(set(a)) > 1:
                delta = min(n-counts[j], remaining)
                counts[j] += delta
                remaining -= delta
        assert not remaining and all(x <= y <= n for x, y in zip(prices, counts))
        assert sum(counts) <= density*decoder.width
        flags = point_set(decoder, counts, density, cut)
        direct = bytes(sum(a.count(i)*v for a, v in zip(lines, counts)) > m*q*n*cut for i in range(q))
        assert flags == direct and flags[0] == 1
        assert sum(v for a, v in zip(lines, counts) if 0 in a) < m*q*n*cut
        counts[special] = 0
        assert point_set(decoder, counts, density, cut)[0] == 0
        print("repeated", density, cut, sum(counts)+n, decoder.width)


def cancelled():
    # Four powers in a plane at L=4, order 12. Condition on the first term.
    q = 256
    f = Field(q)
    laws = Law(12, [2, 2], [])
    words = laws.legal
    t = reduce(xor, laws.powers.values())
    assert laws.inspect(t) == (3, True, True, True)
    patterns = Counter()
    for z, h in product(range(q), repeat=2):
        mask = f.form(z, h, 4)
        a = sum(((mask & w).bit_count() % 2) << i for i, w in enumerate(words))
        if a & 1:
            patterns[a] += 1
    total = sum(patterns.values())
    assert 0 < Q(patterns[15], total) <= Q(11, 42)
    assert Q(patterns[15],total) == Q(21,85)
    joint = {15: 1}
    for _ in range(11):
        child = Counter()
        for a, c in joint.items():
            for y, r in patterns.items():
                child[a & y] += c*r
        joint = child
    zero = sum(c for a, c in joint.items() if not reduce(
        xor, (w for i, w in enumerate(words) if a >> i & 1)))
    assert zero == patterns[15]**11 and sum(joint.values()) == total**11
    print("cancelling plane", patterns, total, Q(patterns[15], total))


if __name__ == "__main__":
    exhaustive()
    hostile()
    cancelled()
    repeated_slots()
    path()
