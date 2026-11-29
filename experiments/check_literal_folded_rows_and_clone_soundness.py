"""Independent exact checks for the balanced-pivot reduction and its clone budget."""

from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import combinations, permutations, product
from math import ceil, comb


def fold(truth_set, allowed):
    """Return the full stored table and its polarity. Set bits denote true."""
    restricted = truth_set & allowed
    other = allowed ^ restricted
    return min(restricted, other), int(restricted > other)


def expand_bit_table(table, position):
    return sum(((table >> ((y >> position) & 1)) & 1) << y for y in range(8))


def subsets(mask):
    sub = mask
    while True:
        yield sub
        if not sub:
            return
        sub = (sub - 1) & mask


def folded_queries():
    weighted_noise_den = 4**7
    records = 0
    old_addresses = {}
    for forbidden, position in product(range(8), range(3)):
        allowed = 255 ^ (1 << forbidden)
        fibres = [(allowed & expand_bit_table(1 << bit, position)).bit_count()
                  for bit in range(2)]
        assert sorted(fibres) == [3, 4]
        masses = Counter()
        for f in range(4):
            address, negative = fold(f, 3)
            pivot = expand_bit_table(address, position) ^ (255 if negative else 0)
            optional = allowed & pivot
            forced = allowed ^ optional
            for extra in subsets(optional):
                noise_weight = 3**(optional.bit_count() - extra.bit_count())
                noise_weight *= 4**(7 - optional.bit_count())
                for first in subsets(allowed):
                    second = first ^ forced ^ extra
                    a, neg_a = fold(first, allowed)
                    b, neg_b = fold(second, allowed)
                    old_addresses.setdefault(a, set()).add(forbidden)
                    raw_a = a ^ (255 if neg_a else 0)
                    raw_b = b ^ (255 if neg_b else 0)
                    assert (raw_a & allowed, raw_b & allowed) == (first, second)
                    assert allowed & ~(pivot | raw_a | raw_b) == 0
                    if a == b and neg_a == neg_b:
                        assert f == 3 and extra == 0
                        key = "equal"
                    elif a == b:
                        assert (raw_a ^ raw_b) == 255
                        key = "opposite"
                    else:
                        key = "proper"
                    masses[key] += noise_weight
                    records += 1
        denominator = 4 * 128 * weighted_noise_den
        assert sum(masses.values()) == denominator
        assert F(masses["equal"], denominator) == F(1, 4) * F(3, 4)**7
        assert F(masses["opposite"], denominator) == (
            (1 + F(1, 4)**fibres[0]) * (1 + F(1, 4)**fibres[1]) / 4)
    assert len(old_addresses[0]) == 8
    print(f"{records:,} folded query records, {7 * records:,} honest evaluations, "
          f"{sum(len(h) > 1 for h in old_addresses.values())} shared raw addresses")


def bin_mass(n, k, p):
    return comb(n, k) * p**k * (1 - p)**(n - k)


@cache
def quarter_cost(a, b):
    pos = [comb(a, j) * 3**(a-j) for j in range(a+1)]
    neg = [comb(b, j) * 3**(b-j) for j in range(b+1)]
    return F(sum(min(i, j) * x * y for i, x in enumerate(pos)
                 for j, y in enumerate(neg)), (a + b) * 4**(a+b))


def price_derivative():
    checks = 0
    for n in range(1, 16):
        bernstein = []
        for j in range(2*n+1):
            total = sum(min(x, j-x)*comb(n, x)*comb(n, j-x)
                        for x in range(max(0, j-n), min(j, n)+1))
            bernstein.append(F(total, 2*n*comb(2*n, j)))
        m = n - 1
        for p in [F(i, 16) for i in range(17)]:
            derivative = 2*n*sum((bernstein[j+1]-bernstein[j])*bin_mass(2*n-1,j,p)
                                 for j in range(2*n))
            ties = sum(bin_mass(m, j, p)**2 for j in range(m+1))
            centered = sum(comb(2*j, j)*comb(2*(m-j), m-j)*(1-2*p)**(2*j)
                           for j in range(m+1)) / 4**m
            assert ties == centered
            assert derivative == (1 - (1-2*p)*ties)/2
            assert 0 <= derivative <= (F(1, 2) if p <= F(1, 2) else 1)
            checks += 1
    all_degrees = {(a, d-a): quarter_cost(a, d-a) for d in range(1, 30)
                   for a in range(d+1)}
    assert {ab for ab, v in all_degrees.items() if v == max(all_degrees.values())} == {
        (14, 15), (15, 14)}
    assert max(all_degrees.values()) == F(194769825489094721, 2089670227099910144)
    price = quarter_cost(15, 15)
    assert price == F(27065987806868645, 288230376151711744)
    assert max(all_degrees.values()) < F(3,32) < price
    print(f"{checks} exact derivative identities and {len(all_degrees)} sign splits")


def directed_repairs():
    checks = 0
    for k in range(4, 9):
        for j in range(k):
            edits = Counter()
            for used in combinations(range(k), j):
                unused = set(range(k)).difference(used)
                edits.update(product(used, unused))
            denominator = comb(k, j)*k*(k-j)
            for word in range(1 << k):
                ones = word.bit_count()
                for leave in (0, 1):
                    directed = sum(count for (a, b), count in edits.items()
                                   if ((word >> a) & 1) == leave
                                   and ((word >> b) & 1) != leave)
                    assert F(directed, denominator) == F(j*ones*(k-ones), k*k*(k-1))
                    checks += 1
    print(f"{checks:,} directed index-repair probabilities")


# Each integer is the exterior corner 2x+y forbidden when the pivot literal is false.
NO = (((0,), (0,)), ((1, 2, 3), (1, 2, 3)))
YES = (((2,), (0,)), ((0, 1, 3), (2, 0, 3)))


def corner(word, k, i, j):
    return 2*((word >> i) & 1) + ((word >> (k+j)) & 1)


def multiplicity(c, side, n):
    divisor = side**(2*n-1)
    return (c + divisor - 1) // divisor


def literal_two_pivots():
    k, n, c = 4, 1, 80
    for raw in range(4):
        costs = [sum(sum(v == raw for v in pair[bits[i]]) for i, pair in enumerate(NO))
                 for bits in product((0, 1), repeat=2)]
        assert min(costs) == 1
    indexed = []
    perfect = (1 << k) - 1  # All x copies are one and all y copies zero.
    yes_rows = 0
    for pivot, (pos, neg) in enumerate(NO):
        copies = multiplicity(c, len(pos), n)
        for a, b in product(range(len(pos)), range(len(neg))):
            for i, j, l, s in permutations(range(k)):
                indexed.append((pivot, pos[a], neg[b], i, j, l, s, copies))
                # The old YES word uses opposite values at its two pivots.
                vp = (1, 0)[pivot]
                assert vp or corner(perfect, k, i, j) != YES[pivot][0][a]
                assert not vp or corner(perfect, k, l, s) != YES[pivot][1][b]
                yes_rows += 2*copies
    total_stars = sum(star[-1] for star in indexed)
    cheats = []
    for word in range(1 << (2*k)):
        signed_cost = [0, 0]
        for v, a, b, i, j, l, s, copies in indexed:
            first, second = (corner(word, k, i, j) == a), (corner(word, k, l, s) == b)
            signed_cost[v] += copies * min(first, second)
        printed = F(sum(signed_cost), 2*total_stars)
        px = F((word & 15).bit_count(), k)
        py = F((word >> k).bit_count(), k)
        q = (1-px)*(1-py)
        iid = (q*q + (1-q)**2/3)/8
        assert iid >= F(1,32)
        injected = F(signed_cost[0], 2*24*80)/4 + 3*F(signed_cost[1], 2*24*9*27)/4
        assert injected >= iid - F(4*n-1, 4*(k-1))
        assert printed >= injected * F(320,323)
        if not printed:
            cheats.append(word)
    assert set(cheats) == {17 << i for i in range(4)}
    assert yes_rows == 15504
    print(f"{len(indexed)} indexed row selections, 256 full clone words, "
          f"{len(cheats)} perfectly extendible clone words at K=4, {yes_rows:,} perfect-lift rows")


@cache
def one_third_min(a, b):
    return F(sum(min(x, y)*comb(a,x)*comb(b,y)*2**(a+b-x-y)
                 for x in range(a+1) for y in range(b+1)), 3**(a+b))


def counted_costs(n, marked):
    """Conditional means per pivot for identical banks with K=4n, by zero pairs."""
    costs = [F(0), F(0)]
    total = 0
    for a, b in product(range(n+1), repeat=2):
        remaining = 2*n-a-b
        if not remaining <= marked <= 2*remaining:
            continue
        patterns = comb(n,a)*comb(n,b)*comb(remaining, marked-remaining)
        patterns *= 2**(2*remaining-marked)
        total += patterns
        costs[0] += min(a,b)*patterns
        costs[1] += one_third_min(n-a,n-b)*patterns
    assert total == comb(4*n,marked)
    return tuple(value/(2*n*total) for value in costs)


def half_star_polynomial(n, corners):
    coefficients = Counter({(0,0): 1})
    for _ in range(n):
        next_coeffs = Counter()
        for (weight, fails), count in coefficients.items():
            for (x,y), forbidden in product(product(range(2), repeat=2), corners):
                next_coeffs[weight+x+y, fails+int(2*x+y == forbidden)] += count
        coefficients = next_coeffs
    return coefficients


def degree_thirty():
    for n in (1, 2, 15):
        tables = [half_star_polynomial(n, corners) for corners, _ in NO]
        direct = [Counter(), Counter()]
        for v, tab in enumerate(tables):
            for (ta, ca), left in tab.items():
                for (tb, cb), right in tab.items():
                    direct[v][ta+tb] += left*right*min(ca,cb)
        for marked in range(4*n+1):
            costs = counted_costs(n, marked)
            for v, (corners, _) in enumerate(NO):
                den = 2*n*comb(4*n,marked)*len(corners)**(2*n)
                assert costs[v] == F(direct[v][marked], den)
    n = 15
    left, right = counted_costs(n, 30)
    nominal = (left + 3*right)/4
    assert nominal == F(983012548215340441476653501, 10486489485395897670553202808)
    eta = F(1, 2**25)
    c = ceil(8**(2*n-1)/eta)
    right_count = 3**(2*n)*multiplicity(c, 3, n)
    actual = (left*c + right*right_count)/(c+right_count)
    cutoff = F(3, 32)
    assert actual < cutoff - F(9, 1000000)
    k = 100000
    price = quarter_cost(n, n)
    lower = (price - 36*eta - F(4*n-1, 4*(k-1))) / (1+eta)
    assert lower > cutoff + F(54, 10000000)
    assert price-74*eta > cutoff + F(1518, 10000000)
    print(f"150 exact bank-type costs; K=60 rounded loss {float(actual):.12f}, "
          f"K={k:,} all-word lower {float(lower):.12f}")


if __name__ == "__main__":
    folded_queries()
    price_derivative()
    directed_repairs()
    literal_two_pivots()
    degree_thirty()
