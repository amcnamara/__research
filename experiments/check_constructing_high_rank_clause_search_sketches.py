"""Independently evaluate binary sketches, their distances, and remaining query budgets."""

from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import comb
from random import Random

from affine_clause_projections import rank
from constructing_high_rank_clause_search_sketches import (
    certified_random_radius, concatenated_rows, fixed_rate_sketch, inner_code, odd_power_sketch, xor_sum,
)
from cyclic_quotient_descent import divide, mul
from partial_native_pins_from_sampler_supports import basis, outside
from relative_quotient_padding import irreducible


def span(rows):
    words = [0]
    for a in rows:
        words.extend([x ^ a for x in words])
    return words


def independently_evaluate(coefficients, point, modulus):
    y = 0
    for a in reversed(coefficients):
        y = divide(mul(y, point), modulus)[1] ^ a
    return y


def inner_and_outer():
    stats = Counter()
    fixtures = ((2, 4, 2, 4, 2), (3, 6, 3, 7, 2), (3, 6, 3, 8, 3), (4, 7, 3, 9, 2))
    for bits, length, distance, points, coefficients in fixtures:
        inner = inner_code(length, bits, distance)
        inner_words = span(inner)
        assert rank(inner) == bits and min(w.bit_count() for w in inner_words[1:]) >= distance
        full = concatenated_rows(bits, length, distance, points, coefficients)
        assert rank(full) == bits*coefficients
        field = irreducible(bits)
        for message, binary in enumerate(span(full)):
            coeff = [(message >> (j*bits)) & ((1 << bits)-1) for j in range(coefficients)]
            symbols = [independently_evaluate(coeff, x, field) for x in range(points)]
            blocks = [(binary >> (j*length)) & ((1 << length)-1) for j in range(points)]
            assert blocks == [inner_words[x] for x in symbols]
            if message:
                assert symbols.count(0) < coefficients
                assert binary.bit_count() >= distance*(points-coefficients+1)
            stats["independent polynomial symbol evaluations"] += points
            stats["binary concatenated messages"] += 1
        for keep in range(len(full)+1):
            assert concatenated_rows(bits, length, distance, points, coefficients, keep) == full[:keep]
            stats["exact truncated generator ranks"] += 1
    return stats


def power_controls():
    stats = Counter()
    for n in (7, 11, 15, 20, 31):
        bits = n.bit_length()
        modulus = irreducible(bits)
        for hidden in sorted({bits, 2*bits, min(3*bits, n-1)}):
            if hidden >= n:
                continue
            code, distance = odd_power_sketch(n, hidden)
            assert rank(code) == n-hidden
            for word in code:
                symbols = [1]*n
                for exp in range(1, distance):
                    symbols = [divide(mul(s, j+1), modulus)[1] for j, s in enumerate(symbols)]
                    assert xor_sum(s for j, s in enumerate(symbols) if word >> j & 1) == 0
                    stats["odd and even power identities"] += 1
            pivots = basis(code)
            for size in range(1, min(distance, 5)):
                for block in combinations(range(n), size):
                    assert outside(sum(1 << j for j in block), pivots)
                    stats["excluded low-weight codewords"] += 1
            if len(code) <= 14:
                words = span(code)
                assert min(w.bit_count() for w in words[1:]) >= distance
                stats["exhaustive power-code words"] += len(words)
    return stats


def fixed_hidden_fractions():
    stats = Counter()
    methods = set()
    rng = Random(15757)
    for n in (11, 31, 73, 161, 379, 1025):
        for rho in (Fraction(1, 8), Fraction(1, 3), Fraction(2, 3)):
            rows, distance, method = fixed_rate_sketch(n, rho)
            methods.add(method)
            assert len(rows) == rank(rows) == n-int(n*rho)
            assert all(w.bit_length() <= n for w in rows)
            for _ in range(30):
                selected = [r for r in rows if rng.getrandbits(1)] or rows[:1]
                assert xor_sum(selected).bit_count() >= distance
                stats["growing fixed-rate combination tests"] += 1
    assert methods == {"odd powers", "concatenation"}
    for n in range(4, 140, 3):
        for h in range(1, n, 3):
            a = certified_random_radius(n, h)
            volume = sum(comb(n, j) for j in range(a+1))
            assert volume**2 <= 1 << h < (volume+comb(n, a+1))**2
            stats["exact random-radius budgets"] += 1
    return stats


def query_parameters():
    stats = Counter()
    # Arithmetic enclosures at these lengths, independent of building the full matrices.
    for log_n in (512, 1024, 2048, 4096):
        n = (1 << log_n)-1
        for h in (n >> 140, 1 << (log_n//2), log_n**2):
            distance = 2*(h//log_n)+1
            limit = min((n >> 186)//2, (distance-2)//32)
            t = limit//16
            d = 2*t+3
            interpolation = 7*d//3
            assert interpolation+1 <= limit and 1+16*limit+d < distance
            if h == log_n**2:
                assert t > 0
            # A power of two above 4e*m/M using m <= n for native inputs.
            exponent = (12*n//limit+1).bit_length()
            assert (1 << exponent)*limit > 11*n
            stats["large integer disclosure and query enclosures"] += 1
    return stats


if __name__ == "__main__":
    for test in (inner_and_outer, power_controls, fixed_hidden_fractions, query_parameters):
        result = test()
        print(", ".join(f"{count:,} {name}" for name, count in result.items()), flush=True)
