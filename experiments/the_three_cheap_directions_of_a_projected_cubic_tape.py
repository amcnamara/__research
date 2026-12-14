"""Read the aligned quotient in coordinates over a field of half the dimension."""
from collections import Counter
from itertools import combinations
from math import log2

import numpy as np

from sidon_interfaces import multiply
from the_visible_cube_after_erasing_a_field_or_a_complement import basis_table


def aligned(d, modulus):
    q = 1 << d

    def mul(a, x):
        return multiply(a, x, 2 * d, modulus)

    def frobenius(a):
        for _ in range(d):
            a = mul(a, a)
        return a

    def trace(a):
        return a ^ frobenius(a)

    inputs = range(q*q)
    table = basis_table({x for x in inputs if not trace(x)})
    bits = {x: i for i, x in enumerate(table)}
    assert len(bits) == q
    omega = next(x for x in inputs if mul(x, x) == x ^ 1)
    field, f = [], []
    for x in inputs:
        a, b = table[x % q], table[x // q]
        z = a ^ mul(omega, b)
        assert trace(mul(z, mul(z, z))) == mul(mul(a, b), a ^ b)
        field.append(z)
        f.append(bits[mul(mul(a, b), a ^ b)])
    assert set(field) == set(inputs)
    directions = [{k*j for k in range(q)} for j in (1, q, q+1)]
    supports = {u: sum(1 << z for z in inputs if f[u ^ z] == f[u] ^ f[z])
                for u in inputs if u}
    sizes = Counter()
    for u, v in combinations(supports, 2):
        heavy = any(u in line and v in line for line in directions)
        n = (supports[u] & supports[v]).bit_count()
        sizes[n] += 1
        assert (n == q) if heavy else (n <= 4)
    assert sizes[q] == 3 * (q-1) * (q-2) // 2
    restricted = 0
    for line in directions:
        mask = sum(1 << x for x in line)
        for u, support in supports.items():
            if u not in line:
                assert (support & mask).bit_count() == 2
                restricted += 1
        # On any translate, the output is binary affine on this line.
        for t in range(q):
            shift = t if q in line else q*t
            assert all(f[shift ^ u ^ v] ^ f[shift] == f[shift ^ u] ^ f[shift ^ v]
                       for u in line for v in line)
    print('half-width', d, 'common fibers', sorted(sizes.items()),
          'off-line tests', restricted)
    return f


def full_cuts(d, f, p, theta):
    """One input, with the rejected and freely accepted term sharing the prefix."""
    q = 1 << d
    psi = np.zeros((q, q*q))
    psi[1, :q] = np.sqrt((1-p)/q)
    psi[0, :q] = np.sqrt(p*(1-theta)/q)
    psi[f[q:], q + np.arange(q*q-q)] = np.sqrt(p*theta/(q*q-q))
    assert abs(np.sum(psi**2)-1) < 1e-13
    kept = psi[f, np.arange(q*q)]**2
    assert abs(sum(kept) - p) < 1e-12
    prob = kept[kept > 0] / p
    entropy = -sum(prob * np.log2(prob))
    h = 0 if theta in (0, 1) else -theta*log2(theta) - (1-theta)*log2(1-theta)
    assert abs(entropy - (d+h+theta*log2(q-1))) < 1e-10
    tails = []
    for cut in range(1, 3*d):
        s = np.linalg.svd(psi.reshape((-1, 1 << cut)), compute_uv=False)
        tails.append(sum(s[1:]**2))
    assert max(tails) <= p*theta+1e-13
    print(f'p={p:.5g} theta={theta:.3f} H={entropy:.7f} '
          f'Delta/p={sum(tails)/p:.7f} rank-one cap={(3*d-1)*theta:g}')


def finite_separation():
    """Only the integer bounds. No construction of the exponentially long state."""
    d = 4097
    b, m = 2*d, 3*d
    inv_eps = m*b**2  # p = b^-2, eps = p/m
    records = (m-1) + m*(m+1)//2
    overhead = (records * (8 * 6912 * 64) * inv_eps**8 - 1).bit_length()
    # theta=1/2. Compare H-d >= d/2 against the largest possible
    # right-hand side with Delta/p <= 4700. Every inequality is integral.
    assert 4700 < 69**2
    assert 6*overhead + 2*(1 + 70**2) < 3*d
    assert d+2 < 4700 < (3*d-1)//2
    print('symbolic half-width', d, 'overhead', overhead, 'old leading target <=',
          d+2, 'new Delta/p >', 4700, 'upper', (3*d-1)//2)


if __name__ == '__main__':
    for size, polynomial in ((3, 67), (5, 1033)):
        visible = aligned(size, polynomial)
        for keep in (1, (2*size)**-2):
            for fraction in (0, 0.25, 0.5, 0.75, 1):
                full_cuts(size, visible, keep, fraction)
    finite_separation()
