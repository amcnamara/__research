"""Formal univariate multipliers in a relative finite-field tower."""

from math import gcd, isqrt, lcm
from cyclic_quotient_descent import divide, modular_power, mul
from cyclic_padding_probes import evaluate


def irreducible(degree):
    for f in range((1 << degree) + 1, 1 << (degree + 1), 2):
        # These controls use degree at most nine.
        if all(divide(f, t)[1] for j in range(1, degree // 2 + 1)
               for t in range((1 << j) + 1, 1 << (j + 1), 2)):
            return f
    raise AssertionError("expected irreducible")


def relative(old, new):
    p, f = irreducible(old), irreducible(new)
    root = next(a for a in range(1 << new) if evaluate(p, a, f) == 0)
    table = {evaluate(v, root, f): v for v in range(1 << old)}
    assert len(table) == 1 << old
    rel = [1]
    x = 2
    for _ in range(new // old):
        coeff = [0] * (len(rel) + 1)
        for i, value in enumerate(rel):
            coeff[i] ^= divide(mul(x, value), f)[1]
            coeff[i + 1] ^= value
        rel = coeff
        x = modular_power(x, 1 << old, f)
    assert x == 2
    rel = [table[v] for v in rel]
    assert rel[-1] == 1
    r = new // old

    def reduce(values):
        coeff = list(values)
        for i in range(len(values) - 1, r - 1, -1):
            for j in range(r):
                coeff[i - r + j] ^= mul(coeff[i], rel[j])
            coeff[i] = 0
        return (coeff + [0]*r)[:r]

    # Evaluate the full binary defining polynomial formally over F2[Z].
    rem = reduce([f >> i & 1 for i in range(new + 1)])
    multipliers = []
    for c in rem:
        q, leftover = divide(c, p)
        assert leftover == 0 and mul(q, p) == c
        multipliers.append(q)
    # A lifted arbitrary proof coefficient may multiply the relation before projection.
    trials = 0
    for exponent in range(3*new + 1):
        shifted = reduce([0]*exponent + [f >> i & 1 for i in range(new + 1)])
        coeff = reduce([0]*exponent + multipliers)
        assert shifted == [mul(q, p) for q in coeff]
        trials += 1
    return r, sum(bool(q) for q in multipliers), trials


def profile():
    primes = []
    p = 7
    while len(primes) < 128:
        if all(p % d for d in range(3, isqrt(p) + 1, 2)):
            primes.append(p)
        p += 8
    degree = [1]
    for p in primes:
        a, order = 2 % p, 1
        while a != 1:
            a = 2*a % p
            order += 1
        assert order > 0 and (p - 1) % order == 0
        degree.append(lcm(degree[-1], order))
    stats = []
    for start in (2, 4, 8, 16, 32, 64):
        ratio = degree[2*start] // degree[start]
        assert ratio * degree[start] == degree[2*start]
        stats.append((start, ratio.bit_length()))
    return stats


if __name__ == "__main__":
    print("relative rank, nonzero formal multipliers, product probes",
          [relative(a, b) for a, b in ((2, 4), (2, 8), (4, 8), (3, 9))])
    print("actual prefix-doubling index bit lengths", profile())
