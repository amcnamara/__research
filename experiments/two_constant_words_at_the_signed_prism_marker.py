"""A dyadic two-name reader and the exact seven-occurrence mixed transfer."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product

from reading_the_guarded_split_twice_at_the_numbered_prism_marker import exact_pair
from signed_gate_recovery_for_qhorn_prism_markers import SignedGuard
from two_route_marker_odds_without_counting_prism_completions import PairCoin


def flips(n, rows):
    """Greedily take simultaneous legal single flips about each constant."""
    if n < 1:
        raise ValueError("need two different words")
    adjacent = defaultdict(set)
    blocked = [set(), set()]
    for row in rows:
        group = [[abs(x) for x in row if int(x < 0) == b] for b in (0, 1)]
        names = set(group[0]+group[1])
        if len(row) != 3 or len(names) != 3 or not group[0] or not group[1]:
            raise ValueError("expected mixed proper triples")
        if min(names) < 1 or max(names) > n:
            raise ValueError("unexpected name")
        for x in names:
            adjacent[x].update(names)
        for b in (0, 1):
            # At word b the true literals have sign positive for b=1.
            if len(group[1-b]) == 1:
                blocked[b].add(group[1-b][0])
    for forbidden in blocked:
        taken = []
        for i in range(1, n+1):
            if i not in forbidden:
                taken.append(i)
                forbidden.update(adjacent[i])
        yield tuple(taken)


def certified_coin(n, k):
    if n < 1 or k < 0 or k > n:
        raise ValueError("bad guaranteed subcube")
    minimum = max(2, (1 << k) + int(k < n))
    lo = Fraction(minimum, 1+minimum)
    hi = Fraction(1 << n, (1 << n)+1)
    bits = n+4
    numerator = int((lo+hi)*(1 << (bits-1)))
    p = Fraction(numerator, 1 << bits)
    bound = max(hi-p, p-lo)+Fraction(1, 1 << bits)
    if bound >= Fraction(1, 6):
        raise ArithmeticError("lost strict error")
    return PairCoin(numerator, bits, bound)


class ConstantPair:
    """Accept a ReceivedJoin. No SAT certificate or old clause list is supplied."""

    def __init__(self, rec):
        self.rec = rec
        self.g = g = SignedGuard(rec, allow_rail_first=True)
        self.cubes = tuple(flips(g.n, g.clauses))
        self.coin = certified_coin(g.n, max(map(len, self.cubes)))
        if not 0 < rec.law.q < Fraction(1, 1 << (rec.law.N + self.coin.bits)):
            raise ValueError("requires calibrated temperature")

    def draw(self, rng):
        return self.coin.draw(rng)

    def refined(self, precision, rng):
        """Error at most 2**(-precision) at maximum degree five.

        Expected time polynomial in the physical input length and 2**precision.
        """
        rows = self.g.clauses
        degree = Counter(abs(x) for c in rows for x in c)
        if precision < 0 or max(degree.values(),default=0) > 5:
            raise ValueError("need nonnegative precision and degree at most five")
        if self.coin.error <= Fraction(1, 1 << precision):
            return self.coin.draw(rng)
        if self.g.n > 66*(precision+1):
            raise ArithmeticError("single-flip guarantee lost")
        count = sum(all(any(v[abs(x)-1] == (x>0) for x in row)
                        for row in rows)
                    for v in product((0,1),repeat=self.g.n))
        return exact_pair(lambda source: int(source.randrange(count+1) != 0), self.rec, rng)


def equality(names):
    """Two different cyclic orders. The result has precisely two solutions."""
    n = len(names)
    if n < 5 or len(set(names)) != n or min(names) <= 0:
        raise ValueError("need at least five distinct positive names")
    other = names[::2] + names[1::2]
    for order, s in ((names, 1), (other, -1)):
        for i in range(n):
            yield (-s*order[i], -s*order[(i+1) % n], s*order[(i+2) % n])


def mixed(n, formula, k):
    """Count = 2 + 2**k times the count on the input (k>=1)."""
    if k < 1 or n < 0:
        raise ValueError("need at least one controlled free bit")
    a, b = 1, 2
    m = 2+2*n+k
    rows = []
    for v in range(3, m+1):
        rows.extend(((-a, -b, v), (a, b, -v)))
    rows.extend(((-a, b, m), (-a, b, -m)))
    for i in range(n):
        u = 3+2*i
        rows.extend(((-u, -u-1, a), (u, u+1, -b)))

    def literal(x):
        if not 1 <= abs(x) <= n:
            raise ValueError("out of range")
        return 1+2*abs(x)+int(x < 0)

    for row in formula:
        if len(row) != 3 or len(set(map(abs, row))) != 3:
            raise ValueError("expected proper ternary input")
        p, q, r = row
        rows.append((literal(p), literal(q), -literal(-r)))
    return m, tuple(rows)


def seven(n, formula, k):
    """A simple, connected, seven-regular ternary mixed formula with the same count."""
    m, rows = mixed(n, formula, k)
    bank = [[] for _ in range(m)]
    f = []
    for row in rows:
        for _ in range(6):
            c = []
            for x in row:
                v = 3*len(f)+len(c)+1
                bank[abs(x)-1].append(v)
                c.append(v if x > 0 else -v)
            f.append(tuple(c))
    for names in bank:
        f.extend(equality(names))
    return 18*len(rows), tuple(f), tuple(map(tuple, bank))


def lift7(bank, bits):
    ans = [None]*sum(map(len, bank))
    for group, bit in zip(bank, bits, strict=True):
        for j in group:
            ans[j-1] = bit
    return tuple(ans)
