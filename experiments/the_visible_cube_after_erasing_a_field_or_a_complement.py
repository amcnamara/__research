"""Quotient verifier. Bit order is first-coordinate low to high, then quotient."""
from collections import Counter
from itertools import combinations, product

import numpy as np

from sidon_interfaces import multiply, rank


def basis_table(space):
    """Enumerate a binary subspace in lexicographic coefficient order."""
    table = [0]
    for a in sorted(space):
        if a not in table:
            table += [w ^ a for w in table]
    assert set(table) == set(space)
    return table


def projected(d, modulus):
    b = 2 * d
    field = range(1 << b)

    def mul(a, x):
        return multiply(a, x, b, modulus)

    def frobenius(x):
        for _ in range(d):
            x = mul(x, x)
        return x

    # Certify the small polynomial bases by checking all nonzero elements.
    assert all(any(mul(x, y) == 1 for y in field) for x in field if x)
    subfield = {x for x in field if x == frobenius(x)}
    assert len(subfield) == 1 << d
    table = basis_table(subfield)
    code = {x: i for i, x in enumerate(table)}
    cube = [mul(x, mul(x, x)) for x in field]
    noncube = min(set(field) - set(cube))
    assert len(set(cube)) == 1 + (len(field) - 1) // 3
    assert {mul(noncube, x) for x in subfield} & subfield == {0}
    print(f'd={d} modulus={modulus} noncube={noncube}')
    for scale in (1, noncube):
        inv = next(x for x in field if mul(scale, x) == 1)
        kernel = {mul(scale, x) for x in subfield}
        trace = [code[z ^ frobenius(z)] for z in (mul(inv, x) for x in field)]
        assert {x for x in field if not trace[x]} == kernel
        assert rank(trace[1 << j] for j in range(b)) == d
        assert all(trace[x] ^ trace[y] == trace[x ^ y] for x, y in product(field, repeat=2))
        f = [trace[c] for c in cube]
        # The same positive open flags map to the subfield and zero.
        accepted = [x for x in table if f[x] == 0]
        assert accepted == (table if scale == 1 else [0])
        # Simultaneous derivative fiber sizes. Linearity of both derivatives
        # makes the zero fiber largest, and it is itself attained.
        supports = [sum(1 << z for z in field if f[z ^ u] == f[z] ^ f[u])
                    for u in field if u]
        single = Counter(w.bit_count() for w in supports)
        double = Counter((v & w).bit_count() for v, w in combinations(supports, 2))
        assert max(single) == 1 << (d + (scale == 1))
        assert max(double) == (1 << d if scale == 1 else 4)
        if scale != 1:
            assert set(single) == {1 << d}
        print('scale', scale, 'flat', len(accepted), '/', len(table),
              'one', sorted(single.items()), 'two', sorted(double.items()))
        if d == 3:
            direct = [Counter(zip((f[x ^ u] ^ f[x] for x in field),
                                  (f[x ^ v] ^ f[x] for x in field)))
                      for u, v in combinations(range(1, len(field)), 2)]
            assert [set(k.values()) for k in direct] == [
                {(v & w).bit_count()} for v, w in combinations(supports, 2)]
            print('direct joint histograms', len(direct))
        yield f


def retained(d, f, p):
    """Genuine Schmidt cuts of a pure prefilter input and the visible test."""
    b = 2 * d
    y, x = np.indices((1 << d, 1 << b))
    graph = (y == np.array(f)[None, :]).ravel()
    psi = graph * np.sqrt(p / (1 << b))
    # Rejection flag is a single false graph word, not an extra output.
    assert not graph[1 << b]
    psi[1 << b] = np.sqrt(1 - p)
    assert abs(psi @ psi - 1) < 1e-12
    mass = psi[graph] ** 2
    assert abs(sum(mass) - p) < 1e-12
    h = -sum((mass / p) * np.log2(mass / p))
    prices = []
    for j in range(1, 3*d):
        s = np.linalg.svd(psi.reshape((-1, 1 << j)), compute_uv=False)
        prices.append(sum(s[1:]**2))
    assert abs(h - b) < 1e-10 and max(prices) <= p + 1e-12
    print(f'b={b} p={p:.6f} H={h:.6f} sum tails/p={sum(prices)/p:.8f} '
          f'ratio={sum(prices)/(p*h):.8f}')


if __name__ == "__main__":
    for size, polynomial in ((3, 67), (5, 1033)):
        _, visible = projected(size, polynomial)
        for keep in (1, (2*size)**-2):
            retained(size, visible, keep)
