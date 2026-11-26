"""Binary character quotients, parity flags and the trace selector."""

from fractions import Fraction
from functools import lru_cache
from itertools import product


def subspaces(n):
    result = {frozenset({0})}
    for v in range(1, 1 << n):
        result.update(space | {x ^ v for x in space}
                      for space in list(result) if v not in space)
    return result


def selected(n, x):
    return sum(1 << (2*i + ((x >> i) & 1)) for i in range(n))


def rank(rows):
    pivots = {}
    for row in rows:
        while row:
            i = row.bit_length() - 1
            if i not in pivots:
                pivots[i] = row
                break
            row ^= pivots[i]
    return len(pivots)


def check_codes(n):
    chars = [selected(n, x) for x in range(1 << n)]
    linear = {x ^ chars[0] for x in chars}
    total = linear | set(chars)
    first_pair = frozenset(range(4))
    masks = set()
    observation_minimum = None
    codes = subspaces(2*n)
    universal_minimum_codes = 0
    for code in codes:
        blind = 0
        intersection_mask = 0
        profiles = []
        for x, active in enumerate(chars):
            supported = {y for y in total if y & ~active == 0}
            assert supported == {0, active}
            profiles.append(frozenset(y for y in code if y & ~active == 0))
            if all(y & ~active for y in code - {0}):
                blind += 1
            if len(code & supported) == 2:
                intersection_mask |= 1 << x
        if len(code) >= 1 << n:
            masks.add(intersection_mask)
        if blind < 2 and (observation_minimum is None or len(code) < observation_minimum):
            observation_minimum = len(code)
        if code == first_pair:
            assert blind == 0
        if len(code) < 1 << n:
            assert any(profiles[x] == profiles[x ^ (1 << i)]
                       for x in range(1 << n) for i in range(n))
        if len(code) == 1 << n:
            rows = [sum(1 << x for x, profile in enumerate(profiles) if v in profile)
                    for v in code]
            universal = rank(rows) == 1 << n
            is_coordinate = any(all(v & ~active == 0 for v in code) for active in chars)
            assert universal == is_coordinate
            universal_minimum_codes += universal
    flats = {0}
    for space in subspaces(n):
        for shift in range(1 << n):
            flats.add(sum(1 << (x ^ shift) for x in space))
    assert masks == flats and observation_minimum == 4
    assert universal_minimum_codes == 1 << n
    return len(codes), len(masks)


def points(mask):
    while mask:
        low = mask & -mask
        yield low.bit_length() - 1
        mask ^= low


def affine_dimension(mask):
    words = list(points(mask))
    span = {0}
    for word in words:
        v = word ^ words[0]
        span |= {s ^ v for s in span}
    return len(span).bit_length() - 1


def check_flags(n):
    universe = (1 << (1 << n)) - 1

    @lru_cache(None)
    def halves(ambient):
        hyperplanes = set()
        for row in range(1, 1 << n):
            for rhs in (0, 1):
                piece = sum(1 << x for x in points(ambient) if (row & x).bit_count() % 2 == rhs)
                if piece.bit_count() * 2 == ambient.bit_count():
                    hyperplanes.add(piece)
        return hyperplanes

    @lru_cache(None)
    def chance(ambient, support):
        if support.bit_count() <= 1:
            return Fraction(support.bit_count())
        options = halves(ambient)
        return sum(chance(h, support & h) for h in options) / len(options)

    worst = Fraction(1)
    for mask in range(1, universe+1):
        d = affine_dimension(mask)
        prob = chance(universe, mask)
        assert prob >= Fraction(1 << d, (2 << d) - 1)
        worst = min(worst, prob)
    return worst


def check_selector():
    # X^5 + X^2 + 1 is irreducible. Confirm that powers of X traverse all nonzero words.
    def mul(a, b):
        result = 0
        while b:
            if b & 1:
                result ^= a
            b >>= 1
            a <<= 1
            if a & 32:
                a ^= 37
        return result

    def powers(a, count):
        result = [1]
        for _ in range(count - 1):
            result.append(mul(result[-1], a))
        return result

    def trace(a):
        result = a
        for _ in range(4):
            a = mul(a, a)
            result ^= a
        assert result in (0, 1)
        return result

    assert len(set(powers(2, 31))) == 31
    masks = []
    for a, b in product(range(32), repeat=2):
        masks.append(sum(trace(mul(a, val)) << i for i, val in enumerate(powers(b, 8))))
    least = Fraction(1)
    for support in range(1, 256):
        odd = 0
        for mask in masks:
            fields = 2*support.bit_count() - (support & mask).bit_count()
            odd += fields % 2
        density = Fraction(odd, len(masks))
        assert Fraction(3, 8) < density <= Fraction(1, 2)
        least = min(least, density)
    return least


if __name__ == "__main__":
    for n in (2, 3):
        codes, filters = check_codes(n)
        print(f"n={n}: {codes} codes, {filters} distinct affine filters, minimum base degree 4")
        print(f"exact flag minimum over all nonempty truth tables: {check_flags(n)}")
    print(f"three-bit density minimum over 1,024 trace-selector seeds: {check_selector()}")
