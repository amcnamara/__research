"""Short public mask after a fixed herald. All choices are counted with multiplicity."""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from math import comb
from random import Random

import numpy as np

from a_late_cubic_parity_and_an_early_correlated_filter import cubes, signs
from adding_the_misses_of_one_late_parity_challenge import cube, lists, matrix, reply, score, sign
from sidon_interfaces import multiply, rank


def rem(a, b):
    while a.bit_length() >= b.bit_length():
        a ^= b << (a.bit_length()-b.bit_length())
    return a


def coprime(a, b):
    while b:
        a, b = b, rem(a, b)
    return a == 1


@lru_cache(None)
def modulus(k):
    assert k >= 2
    # If reducible, some irreducible factor has degree at most k/2.
    for f in range((1 << k)+1, 2 << k, 2):
        x = 2
        for j in range(k//2):
            x = multiply(x, x, k, f)
            if not coprime(x ^ 2, f):
                break
        else:
            return f
    raise AssertionError


def question(b, k, x, y):
    """AGHP packed columns in the power basis. Last column can be partial."""
    f = modulus(k)
    mask, v = 0, 1
    for pos in range(0, b, k):
        z = v
        for i in range(min(k, b-pos)):
            mask |= ((1-sign(z, y))//2) << (pos+i)
            z = multiply(z, 2, k, f)
        v = multiply(v, x, k, f)
    return mask


def packed(b, k):
    return [question(b, k, x, y) for x in range(1 << k) for y in range(1 << k)]


def walsh(b, masks):
    freq = Counter(masks)
    out = [freq[x] for x in range(1 << b)]
    for i in range(b):
        for x in range(1 << b):
            if x >> i & 1:
                y = x ^ (1 << i)
                out[y], out[x] = out[y]+out[x], out[y]-out[x]
    assert out[0] == len(masks)
    return out


def subfield(k, t):
    """Use the first k coordinates in the basis of F_(2^k)[Y]/(Y^2+Y+1)."""
    b = 2*k
    x = list(range(1 << k))
    assert k % 2 == 1 and all(multiply(v, v, k, modulus(k)) ^ v ^ 1 for v in x)
    ys = np.array([multiply(v, multiply(v, v, k, modulus(k)), k, modulus(k)) for v in x])
    assert sorted(ys) == x
    # On a product of k fair flags the optimal local reply to each mask
    # is the best affine approximation to that bit of the cube.
    H = signs(1 << k)
    agreement = H[:, ys] @ H
    assert all(agreement[j, 0] == 0 for j in range(1, len(x)))
    best = abs(agreement).max(axis=1)
    assert set(best[1:]) == {1 << ((k+1)//2)}
    answers = []
    for family in ([1 << i for i in range(b)], packed(b, t), list(range(1 << b))):
        lookup = np.array(family) % (1 << k)
        zero = F(int(agreement[lookup, 0].sum()), len(family)*len(x))
        affine = F(int(best[lookup].sum()), len(family)*len(x))
        bias = F(max(map(abs, walsh(b, family)[1:])), len(family))
        answers.append((zero, affine, bias))
    assert answers[0][0] == F(1, 2)
    assert answers[1][2] <= F((b-1)//t, 1 << t)
    assert answers[2][0] == F(1, 1 << k)
    if b == 14:
        assert [row[1] for row in answers] == [F(9, 16), F(23, 128), F(135, 1024)]
        assert len(set(packed(b, t))) == 241
    print('subfield, seed bits, distinct', b, 2*t, len(set(packed(b, t))),
          'basis,packed,uniform (zero,best,bias)', answers)


def pilot():
    # Unpacked variant for the first comparison. This mask family uses one
    # character of y x^i per power, unlike the packed theorem underneath.
    family = []
    for x in range(16):
        for y in range(16):
            v, z = y, 0
            for i in range(6):
                z |= (v & 1) << i
                v = multiply(v, x, 4, 19)
            family.append(z)
    assert len(set(family)) == 43 and sum(not (a & 7) for a in family) == 48
    assert max(walsh(6, family)[1:]) == 80
    assert sum(n*n for n in Counter(family).values()) == 2624


def attack(b, h, masks):
    """Build h independent input columns isotropic for every supplied mask."""
    f = modulus(b)
    def cubed(z):
        return multiply(z, multiply(z, z, b, f), b, f)
    assert b > (h-1)*(len(masks)+1)
    basis = []
    images = {0: 0}
    for _ in range(h):
        for z in range(1, 1 << b):
            if z not in images and all(sign(a, cubed(z)^cubed(w)^cubed(z ^ w)) == 1
                                       for w in basis for a in masks):
                break
        else:
            raise AssertionError
        basis.append(z)
        images.update({z ^ v: cubed(z) ^ u for v, u in images.items()})
    assert len(images) == 1 << h and rank(basis) == h
    assert all(sign(a, cubed(x) ^ response) == 1
               for x, response in images.items() for a in masks)
    return basis


def attacks():
    rng = Random(713)
    for b, h, t in [(10, 5, 1), (14, 4, 3), (16, 3, 6)]:
        top = Counter(packed(b, 4)).most_common(t)
        chosen = [a for a, _ in top]
        basis = attack(b, h, chosen)
        print('heavy masks', b, chosen, 'reply basis', basis,
              'mass', F(sum(n for a, n in top), 256))
        for _ in range(32):
            attack(b, h, rng.sample(range(1, 1 << b), t))


def rectangles():
    # Fixed correlated herald from the full-mask parent, counting every
    # rectangle, including the nonclosing ones and their pair leakage.
    b, t = 5, 2
    q = 1 << b
    H = signs(q)
    x = np.arange(q)
    f = 1 + (x[:, None]+3*x[None, :]+x[:, None]*x[None, :]) % 7
    assert np.linalg.matrix_rank(f) == 7
    phase = cubes(b)[x[:, None] ^ x[None, :]]
    family = packed(b, t)
    pairs = [a ^ c for a in family for c in family]
    chi, chi2 = walsh(b, family), walsh(b, pairs)
    assert [j*j for j in chi] == chi2
    for signmask in (np.ones_like(f), H):
        g = signmask*f
        hist = np.zeros(q, dtype=np.int64)
        for i, j in np.ndindex(q, q):
            d = phase[i] ^ phase[j]
            v = g[i]*g[j]
            np.add.at(hist, d[:, None] ^ d[None, :], v[:, None]*v[None, :])
        traces = []
        for a in x:
            M = g*H[a, phase]
            traces.append(int(((M @ M.T)**2).sum()))
        assert sum(traces) == q*hist[0]
        if signmask is not H:
            assert hist[0] == 36210301
        values = []
        for masks, chars in ((family, chi), (pairs, chi2)):
            a = sum(traces[i] for i in masks)
            assert int(hist @ chars) == a
            denominator = q**4*7**4
            err = max(map(abs, chars[1:]))
            assert abs(a-len(masks)*hist[0]) <= err*denominator
            assert a <= len(masks)*3*(denominator//q) + err*denominator
            if signmask is not H:
                assert a > len(masks)*hist[0]
            values.append(F(a, len(masks)))
        assert (hist[0], *values) == ((26703005, 28672593, 27395116)
                                     if signmask is H else (36210301, 98256585, 58404634))
        print('fourth traces signed?', signmask is H, 'uniform', hist[0], 'single,pair', values)


def measures(family, adverse):
    """The same three retained records and the same local Pauli strategy."""
    n = 10
    keep = [9, 11, 15]
    z = len(family)
    operators = np.stack([reply(a) for a in family])
    C = np.zeros((16, 4, 4), dtype=complex)
    pair = np.zeros_like(C)
    anti = 0
    for i, a in enumerate(family):
        for x in range(16):
            C[x] += sign(a, cube(x, 4))*operators[i]
        for k, c in enumerate(family):
            op = operators[i].conj().T @ operators[k]
            anti += int(np.array_equal(op, -operators[k] @ operators[i]))
            pair += np.array([sign(a ^ c, cube(x, 4)) for x in range(16)])[:, None, None]*op
    assert np.array_equal(C.conj().transpose(0, 2, 1) @ C, pair)
    assert not np.array_equal(pair, np.broadcast_to(z*z*np.eye(4), C.shape))
    # Same scaling as the earlier exact common-miss control. SVD checks use floats.
    scale = 4*(1+n*n)
    g = np.zeros((16, 4), dtype=complex)
    e = np.zeros_like(g)
    for x in range(16):
        d = (x & 1) + (x >> 3)
        g[x, 0] = 3**(2-d)
        if d == 2:
            e[x, 3] = 1j if x == 9 or (x == 15 and adverse) else -1j
    v = g+e
    for j in (1, 2, 3):
        left, s, right = np.linalg.svd(matrix(v, j), full_matrices=False)
        assert abs(s[1:] @ s[1:]-4) < 1e-9 and lists(j, n)[2][keep].all()
        np.testing.assert_allclose(np.outer(left[:, 0]*s[0], right[0]), matrix(g, j), atol=1e-9)
    diagonal = score(g, C, g)
    cross = 2*score(e, C, g)
    tail = score(e, C, e)
    assert np.array_equal(diagonal+cross+tail, score(v, C, v))
    def total(s):
        assert sum(s[keep]).is_integer()
        return F(int(sum(s[keep])), z)
    signed = total(score(v, C, v))/6
    absolute = total(abs(score(v, C, v)))/6
    first = total(abs(diagonal))
    second = F(int(sum(score(g, pair, g)[keep])), z*z)
    signal = total(abs(score(v, C, v)))
    assert signal >= 0 and float(signal) <= 4+2*(4*float(second))**.5+float(first)+1e-9
    assert signal <= 4+first+sum(abs(cross[keep]))/z
    return anti, signed, absolute, first, second, total(cross), signal


def grouped():
    results = {}
    for name, family in (('all', list(range(16))), ('packed', packed(4, 2)),
                         ('shifted', [a ^ 1 for a in packed(4, 2)]),
                         ('basis', [1, 2, 4, 8])):
        for altered in [False, True]:
            row = measures(family, altered)
            results[name, altered] = row
            if name in ('packed', 'shifted'):
                assert max(map(abs, walsh(4, family)[1:])) == len(family)//4
            print('work', name, altered, 'anti, signed, absolute, first, square, mixed, signal', row)
    assert results['packed', False] == (64, F(3,4), F(3,4), F(3,2), F(3,2), 3, F(9,2))
    assert results['packed', True][1:3] == (F(5,12), F(7,12))
    for altered in [False, True]:
        assert results['shifted', altered] == results['all', altered]
    anti, signed, absolute, first, second, mixed, signal = results['shifted', False]
    assert (anti, signed, absolute, mixed, signal) == (16, F(15,16), F(15,16), 3, F(45,8))
    assert signal > 4+max(first, second)


def seed_size(b, m, M, cap):
    eta = (M/(m*cap))**4/2
    eps = (M/(m*m*cap))**4/6
    k = 2
    while F((b-1)//k, 1 << k) > eta:
        k += 1
    exponent = 0
    while F(1, 1 << exponent) > eps:
        exponent += 1
    assert 3*eps + eta <= (M/(m*cap))**4
    assert 3*eps + eta**2 <= (M/(m*m*cap))**4
    return k, exponent


def price():
    b, m = 4097, 4099
    beta, p = F(2, 5), F(1, 36)
    k, exponent = seed_size(b, m, beta*p, 1)
    assert 2*k < b
    # Round log of inverse beta and endpoint count upward.
    records = (comb(m+1, 2)-1).bit_length()
    charge = beta*(b-2-records-1-2*exponent-3)
    assert (2*k, exponent, charge) == (162, 125, F(7634, 5))
    old_k = 2
    while F((b-1)//old_k, 1 << old_k) > (beta*p/(m*m))**4/2:
        old_k += 1
    assert old_k > k
    print('width, seed bits, list exponent, guaranteed charge over p',
          b, 2*k, exponent, charge, 'equal-budget bits', 2*old_k)
    rng = Random(32001)
    f = modulus(k)
    queries = [question(b, k, rng.randrange(1 << k), rng.randrange(1 << k)) for _ in range(4)]
    assert all(v.bit_length() <= b for v in queries) and len(set(queries)) == 4
    print('modulus', hex(f), 'four seeded mask weights', [v.bit_count() for v in queries])


if __name__ == '__main__':
    pilot()
    for u, r in [(3, 3), (5, 3), (7, 4)]:
        subfield(u, r)
    attacks()
    rectangles()
    grouped()
    price()
