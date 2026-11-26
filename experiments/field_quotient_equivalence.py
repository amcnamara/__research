"""Exercise the binary-tap compiler, the nonzero affine section, and affine Frobenius division."""
from functools import reduce
from operator import xor

from gold_mask_proofs import integer_poly_mul, mod


def polynomial_divmod(a, b):
    quotient = 0
    while a and a.bit_length() >= b.bit_length():
        bit = a.bit_length() - b.bit_length()
        quotient ^= 1 << bit
        a ^= b << bit
    return quotient, a


def inverse_mod(a, b):
    x, y = 1, 0
    while b:
        q, remainder = polynomial_divmod(a, b)
        a, b = b, remainder
        x, y = y, x ^ integer_poly_mul(q, y)
    assert a == 1
    return x


def bits(num):
    while num:
        low = num & -num
        yield low.bit_length() - 1
        num ^= low


def pow_field(a, e, modulus):
    result = 1
    while e:
        if e & 1:
            result = mod(integer_poly_mul(result, a), modulus)
        a = mod(integer_poly_mul(a, a), modulus)
        e >>= 1
    return result


def dot(a, b, modulus):
    return mod(integer_poly_mul(a, b), modulus)


def trace(a, k, modulus):
    result = 0
    for _ in range(k):
        result ^= a
        a = dot(a, a, modulus)
    assert result in (0, 1)
    return result


def cyclic_product(a, b, period):
    mask = (1 << period) - 1
    return reduce(xor, (((b << shift) & mask) ^ (b >> (period - shift))
                        for shift in bits(a)), 0)


def check_binomial():
    k, h, r, m = 7, 21, 49, 127
    period = r * m
    modulus = (1 << h) | (1 << k) | 1
    other, remainder = polynomial_divmod((1 << r) | 1, modulus)
    assert not remainder
    projector = integer_poly_mul(other, inverse_mod(other, modulus))
    projector = mod(projector, (1 << r) | 1)
    tag = sum(1 << (j*m) for j in bits(projector))

    gen = 1
    for cand in range(2, 100):
        gen = pow_field(cand, ((1 << h)-1)//m, modulus)
        if gen != 1:
            break
    assert gen != 1 and pow_field(gen, m, modulus) == 1
    basis = [pow_field(gen, j, modulus) for j in range(k)]
    words = [reduce(xor, (basis[j] for j in bits(i)), 0) for i in range(1 << k)]
    assert len(set(words)) == 1 << k
    dual = {}
    for a in words:
        coords = sum(trace(dot(a, e, modulus), k, modulus) << j for j, e in enumerate(basis))
        if coords.bit_count() == 1:
            dual[coords.bit_length()-1] = a
    assert len(dual) == k

    masks = []
    for index in range(1, 4):
        poly = 0
        for t in range(k):
            for j in bits(dual[index]):
                poly ^= 1 << (((j*m+r) << t) % period)
        masks.append(cyclic_product(poly, tag, period))
    primitive = dot(2, gen, modulus)
    powers = [1]
    for _ in range(1, period):
        powers.append(dot(powers[-1], primitive, modulus))
    assert len(set(powers)) == period and dot(powers[-1], primitive, modulus) == 1

    def evaluate(p, i):
        return reduce(xor, (powers[(i*t) % period] for t in bits(p)), 0)

    # Simultaneous Frobenius copies have to transport the bit basis too.
    transported = {}
    y = 2
    for j in range(h):
        transported[y] = j
        y = dot(y, y, modulus)
    assert len(transported) == h
    a, b, c = masks
    # A two-literal clause and a nonlinear three-literal clause. The NO copy adds x and ¬x.
    violations = [cyclic_product(a ^ 1, b, period),
                  cyclic_product(cyclic_product(a, b ^ 1, period), c ^ 1, period)]
    positive = [(0, violations[0]), (1, violations[1])]
    index_of = {x: i for i, x in enumerate(powers)}
    section = []
    for assignment in range(8):
        z = words[(assignment << 1) | 1]
        w = dot(pow_field(2, pow(m, -1, r), modulus),
                pow_field(z, pow(r, -1, m), modulus), modulus)
        assert pow_field(w, r, modulus) == z and pow_field(w, m, modulus) == 2
        assert trace(dot(dual[0], z, modulus), k, modulus) == 1
        section.append(index_of[w])
    counts = []
    for tagged in (positive, positive + [(2, a), (3, a ^ 1)]):
        combined = 1
        for idx, v in tagged:
            combined ^= cyclic_product(1 << (m*idx), v, period)
        f = 1 ^ cyclic_product(tag, combined, period)
        zero_orbits = 0
        # One representative per binary conjugacy orbit, then verify its full multiplicity.
        todo = set(range(period))
        while todo:
            i = min(todo)
            orbit = {i}
            j = (2*i) % period
            while j != i:
                orbit.add(j)
                j = (2*j) % period
            todo.difference_update(orbit)
            value = evaluate(f, i)
            y0 = powers[(i*m) % period]
            if y0 in transported:
                z = powers[(i*r) % period]
                j = transported[y0]
                raw = [trace(dot(pow_field(dual[t], 1 << j, modulus), z, modulus),
                             k, modulus) for t in range(1, 4)]
                x, ybit, zbit = raw
                bad = [(x ^ 1)*ybit, x*(ybit ^ 1)*(zbit ^ 1)]
                if len(tagged) == 4:
                    bad += [x, x ^ 1]
                expected = reduce(xor, (pow_field(y0, t, modulus)
                                       for t, v in enumerate(bad) if v), 0)
            else:
                expected = 1
            assert value == expected
            zero_orbits += (not value)*len(orbit)
        for word, i in enumerate(section):
            assert [evaluate(p, i) for p in masks] == [(word >> j) & 1 for j in range(3)]
        counts.append(zero_orbits)
    assert counts[0] > 0 and counts[1] == 0
    return period, counts


def check_affine_division():
    # Array index e+1 denotes the coefficient of X^(2^e); index 0 is a constant.
    modulus = 11
    count = 0
    for degree in (0, 1, 2, 3):
        for shift in range(8):
            base = [shift, 1]
            for j in range(degree):
                direction = 1 << j
                val = reduce(xor, (dot(c, pow_field(direction, 1 << t, modulus), modulus)
                                  for t, c in enumerate(base[1:])), 0)
                previous = base
                square = [dot(c, c, modulus) for c in previous]
                base = [square[0], 0] + square[1:]
                for t, coeff in enumerate(previous):
                    base[t] ^= dot(val, coeff, modulus)
            for extra in range(5):
                high = [pow_field(c, 1 << extra, modulus) for c in base]
                # Make a nontrivial affine-linearized dividend as a sum of two multiples.
                dividend = [high[0]] + [0]*extra + high[1:]
                for t, coeff in enumerate(base):
                    dividend[t] ^= dot(3, coeff, modulus)
                coeffs = dividend[:]
                while len(coeffs) >= len(base):
                    gap = len(coeffs)-len(base)
                    lead = coeffs[-1]
                    coeffs[0] ^= dot(lead, pow_field(base[0], 1 << gap, modulus), modulus)
                    for i in range(1, len(base)):
                        coeffs[i+gap] ^= dot(lead, pow_field(base[i], 1 << gap, modulus), modulus)
                    assert coeffs[-1] == 0
                    coeffs.pop()
                assert not any(coeffs)
                count += 1
    return count


if __name__ == '__main__':
    period, counts = check_binomial()
    print(f'{period} cyclic roots per formula, zero counts {counts}; '
          f'{check_affine_division()} affine-linearized divisions')
