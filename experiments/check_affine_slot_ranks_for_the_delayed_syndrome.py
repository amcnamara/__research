"""Independent coefficient and rank tests on the amplified affine sampler."""
from fractions import Fraction as F
from functools import reduce
from itertools import product
from math import ceil
from operator import xor

import numpy as np

from near_uniform_protected_syndromes_by_affine_sampling import Field, parameters


# The nonzero powers of the generator in the four-element field.
POWERS = (1, 2, 3)


def mul(x, y):
    if not x*y:
        return 0
    return POWERS[(POWERS.index(x)+POWERS.index(y)) % 3]


def poly(row, a):
    return row[0] ^ reduce(xor, (mul(c, POWERS[POWERS.index(a)*i % 3])
                                  for i, c in enumerate(row[1:], 1) if a), 0)


def small():
    f = Field(4)
    profiles = {2: ([8, 6, 8, 8], 48), 3: ([8, 8, 4, 4], 64), 4: ([8, 2, 8, 8], 64)}
    for m in profiles:
        lines = [tuple(u ^ mul(j, v) for j in range(m))
                 for u, v in product(range(4), repeat=2)]
        assert all(len(set(row)) == (1 if i % 4 == 0 else m) for i, row in enumerate(lines))
        for i in range(m):
            for j in range(i):
                assert len({(r[i], r[j]) for r in lines}) == 16
                assert {(r[i], r[j]) for n, r in enumerate(lines) if n % 4} == {
                    (u, v) for u, v in product(range(4), repeat=2) if u != v}
        full = set()
        fixed = [set() for _ in range(4)]
        minimum = 257
        for w in product(range(4), repeat=4):
            answers = [tuple(poly(tuple(w[i] for i in line), x) for line in lines)
                       for x in range(4)]
            for x in range(4):
                fixed[x].add(answers[x])
            bits = bytes((answers[x][i] & h).bit_count() % 2
                         for i, x, h in product(range(16), range(4), range(4)))
            assert bits == f.word(1, m, lambda point: w[point[0]])
            assert all(a == 0 and b ^ c == d for a, b, c, d in zip(
                *(bits[j::4] for j in range(4)), strict=True))
            full.add(bits)
            if any(w):
                minimum = min(minimum, sum(bits))
        ranks = [len(values).bit_length()-1 for values in fixed]
        assert [2**r for r in ranks] == list(map(len, fixed))
        assert (ranks, minimum) == profiles[m] and len(full) == 256
        print('F4: slots, fixed-argument ranks, complete rank, minimum', m, ranks, 8, minimum)


def costs():
    """Independent worst-case printer inequalities using integer dimensions."""
    for den in (8, 10, 100, 1000, 10**6):
        eps = F(1, den)
        d, m, q, b = parameters(123, eps)
        for j in range(4, d+1):
            threshold = F(3*256**j, 2*189**j)
            slots = ceil(threshold)
            assert (16*den*slots <= 2**j) == (j == d)
        assert slots == m and q//4 < max(64*123, 64*m, den) <= q
        assert q > 0 and not q & (q-1) and q.bit_length() % 2 == 1
        assert b == q**(4*d)
        prob = 2/threshold
        # Pairwise independence gives E[X^2] exactly at this support density.
        hit = m*prob/(1+(m-1)*prob)
        lower = hit*(q-m+1)/(2*q)
        assert lower >= F(21, 64)
        k = b*b
        a = 2*b*b
        r = max(b+1, 16+ceil(F(128*a, b)))
        g = r*b+a+b+F(b, 3)
        bound = 2*(r*b+a)+5*g
        assert bound <= 3000*b*b
        n_max = k*b+8*bound
        assert 4*21*k*b > 64*n_max
        eta = F(m, 2**d)
        # Worst-case integer roundoff and mode loss across all repetition counts.
        assert eta+F(1, k) <= F(1, 16)
        assert (F(8*bound, k*b) + 4*(eta+F(1, k))
                + F(1+(k+2*r).bit_length(), k)) < eps
        print('Loss denominator, degree, slots, field, exponent, log2 B',
              den, d, m, q, 12*d, b.bit_length()-1)


def real_lines():
    """A true d=14 compatible rank-one tensor, evaluated without expanding it."""
    d, m, q, b = parameters(123, F(1, 8))
    assert (d, m, q, b) == (14, 105, 16384, 2**784)
    # Verify a primitive element directly by the shift recurrence for x^14+x^5+1.
    power = np.zeros(q-1, np.int32)
    y = 1
    for i in range(q-1):
        power[i] = y
        z = y << 1
        z ^= (q+33) if z & q else 0
        w = z << 1
        w ^= (q+33) if w & q else 0
        y ^= z ^ w
    assert y == 1 and len(set(power.tolist())) == q-1
    log = np.zeros(q, np.int32)
    log[power] = np.arange(q-1)

    def mul_all(x, y):
        return np.where((x == 0) | (y == 0), 0, power[(log[x]+log[y]) % (q-1)])

    field = Field(q)
    assert field.modulus == q+33
    # Select label i in block {i,i+41,i+82}. All choices between blocks coexist.
    # At each of the first 13 factors the evaluation at 1 is 1, paired with form 1.
    marker = sum(1 << i for i in range(41))
    lead = (1, 1)*(d-1)
    all_x = np.arange(q, dtype=np.int32)
    tri = np.array(list(field.triples(q)), dtype=np.int32)
    assert np.array_equal(np.sort(tri.ravel()), all_x[1:])
    assert np.all(tri[:, 0] ^ tri[:, 1] == tri[:, 2])
    for delta in (0, 7):
        direction = (0,)*len(lead)+(delta,)
        points = tuple(field.sample(lead+(1,), direction, m))
        last = 1 ^ mul_all(np.arange(m), delta)
        assert points == tuple(lead+(i,) for i in last.tolist())
        assert len(set(points)) == (1 if not delta else m)
        # Dense coefficients 0..40 are all ones.
        coeff = np.zeros(m, np.int32)
        for _ in range(41):
            coeff = 1 ^ mul_all(coeff, last)
        for j, p in enumerate(points):
            v = marker
            for i in range(d-1):
                assert (v & field.form(*p[2*i:2*i+2], 123)).bit_count() % 2 == 1
            assert int(coeff[j]) == field.eval([1]*41, p[-1])
        value = np.zeros(q, np.int32)
        for c in reversed(coeff):
            value = mul_all(value, all_x) ^ c
        roots = np.where(value == 0)[0]
        assert len(roots) <= m-1 and value[0] == 1
        if delta == 0:
            assert len(roots) == 2
        for x in {0, 1, 7, q-1, *roots.tolist()}:
            assert field.eval(coeff.tolist(), x) == int(value[x])
            bits = np.array([(h & int(value[x])).bit_count() % 2 for h in all_x.tolist()])
            assert int(bits.sum()) == (q//2 if value[x] else 0)
            assert not any(bits[tri].sum(axis=1) % 2)
        print('Q=16384: final slope, slots, roots, nonzero distance on the line',
              delta, m, len(roots), F(q-len(roots), 2*q))


if __name__ == '__main__':
    small()
    costs()
    real_lines()
