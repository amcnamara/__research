"""Check formal residuals, primary powers, matrix substitutions and universal CE witnesses."""

from collections import Counter
from itertools import product

from field_quotient_equivalence import bits, dot, polynomial_divmod, pow_field
from gold_mask_proofs import integer_poly_mul as mul, mod


def power(a, exponent):
    result = 1
    while exponent:
        if exponent & 1:
            result = mul(result, a)
        a = mul(a, a)
        exponent >>= 1
    return result


def compose(p, x):
    out = 0
    for j in reversed(range(p.bit_length())):
        out = mul(out, x) ^ (p >> j & 1)
    return out


def candidate(h, period, k, t):
    base = 1 ^ (1 << period)
    e = 1 << (t-1).bit_length()
    a = pow(e, -1, period) if period > 1 else 1
    m = e*a
    step = sum(1 << (1+period*i) for i in range((m-1)//period))
    f, fs, diff = 0, 0, 0
    for j in reversed(range(h.bit_length())):
        diff = (diff << 1) ^ mul(fs, step)
        f = (f << 1) ^ (h >> j & 1)
        fs = (fs << m) ^ (h >> j & 1)
    assert f == h and mul(base, diff) == f ^ fs
    product_prefix, quotient, previous = 1, 0, 0
    for i in range(1, k+1):
        stripped = 1 if i == 1 else mul(previous, previous)
        previous = mul(base, stripped)
        quotient ^= mul(product_prefix, stripped)
        product_prefix = mul(product_prefix, previous ^ 1)
    geometric = 0
    for _ in range(t):
        geometric = mul(geometric, product_prefix) ^ 1
    q = diff ^ mul(fs, mul(quotient, geometric))
    residual = h ^ mul(base, q)
    assert residual == mul(fs, power(product_prefix, t))
    return residual


def irreducible_polynomials(k):
    result = []
    for d in range(1, k+1):
        for f in range(1 << d, 2 << d):
            if all(mod(f, p) for p in result if 2*(p.bit_length()-1) <= d):
                result.append(f)
    return result


def one_bit_ce(wanted):
    # Coordinate prime 7, tag prime 3. One inactive flag and one clause.
    l = 21
    z, y = 1 << 3, 1 << 7
    b = (1 << l) ^ 1
    residue_mask = z ^ power(z, 2) ^ power(z, 4)
    inactive = sum(1 << (3*i) for i in range(7))
    tag = 1 ^ y ^ power(y, 2)
    viol = residue_mask ^ wanted
    f = mod(tag ^ mul(1 ^ tag, inactive ^ mul(y, viol)), b)
    return power(f, 3) ^ 1


def matrix_multiply(a, b, n):
    rows = []
    for row in a:
        value = 0
        for i in bits(row):
            value ^= b[i]
        rows.append(value)
    return tuple(rows)


def eval_matrix(p, x):
    # Reduce large exponents by a directly measured matrix recurrence.
    n = len(x)
    identity = tuple(1 << i for i in range(n))
    term = identity
    seen = {}
    states = []
    while term not in seen:
        seen[term] = len(states)
        states.append(term)
        term = matrix_multiply(term, x, n)
    start = seen[term]
    period = len(states)-start
    out = [0]*n
    for j in bits(p):
        v = states[j if j < start else start+(j-start) % period]
        out = [a ^ b for a, b in zip(out, v)]
    return tuple(out)


def main():
    counts = Counter()
    polys = irreducible_polynomials(6)
    for l in (1, 3, 5, 7, 9):
        for h, k, t in product((0, 1, 3, 19, 47), (1, 2, 3), (1, 2, 3, 5)):
            residual = candidate(h, l, k, t)
            for p in polys:
                if p.bit_length()-1 > k:
                    break
                should_vanish = bool(mod((1 << l) ^ 1, p)) or mod(h, p) == 0
                assert (mod(residual, power(p, t)) == 0) == should_vanish
                counts['primary powers'] += 1
            counts['formal residuals'] += 1
    hs = [one_bit_ce(i) for i in (0, 1)]
    obstructing = [{p for p in polys if not mod((1 << 21) ^ 1, p) and mod(h, p)} for h in hs]
    assert [len(ps) for ps in obstructing] == [1, 1] and not set.intersection(*obstructing)
    assert all(p.bit_length()-1 == 6 for ps in obstructing for p in ps)
    counts['minimum common test dimension'] = sum(p.bit_length()-1 for p in set.union(*obstructing))
    for h in hs:
        residual = candidate(h, 21, 3, 3)
        assert residual != 0
        for n in (1, 2, 3):
            for a in product(range(1 << n), repeat=n):
                assert not any(eval_matrix(residual, a))
                counts['matrix substitutions'] += 1
        # Primitive bad roots appear in GF(64), and their multiplication operators fail.
        roots = [a for a in range(64) if pow_field(a, 21, 67) == 1]
        bad = [a for a in roots if mod(compose(h, a), 67)]
        assert len(bad) == 6
        for a in bad:
            throw = tuple(dot(a, 1 << j, 67) for j in range(6))
            assert any(eval_matrix(residual, throw))
            counts['degree-six counterexamples'] += 1
    print(dict(counts))


if __name__ == '__main__':
    main()
