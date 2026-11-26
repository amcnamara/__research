"""Exact shear distributions, odd projections, and determinant updates over F2."""
from collections import Counter
from fractions import Fraction
from itertools import product
from random import Random


def unit(n):
    return tuple(1 << i for i in range(n))


def column_map(columns, x):
    y = 0
    while x:
        b = x & -x
        y ^= columns[b.bit_length()-1]
        x ^= b
    return y


def mul(a, b):
    return tuple(column_map(a, v) for v in b)


def add(a, b):
    return tuple(x ^ y for x,y in zip(a,b))


def invert(a):
    n = len(a)
    basis = {}
    for i,x in enumerate(a):
        y = 1 << i
        while x:
            j = x.bit_length()-1
            if j not in basis:
                basis[j] = x,y
                break
            u,v = basis[j]
            x ^= u
            y ^= v
    if len(basis) != n:
        return None
    cols = []
    for x in unit(n):
        y = 0
        while x:
            u,v = basis[x.bit_length()-1]
            x ^= u
            y ^= v
        cols.append(y)
    return tuple(cols)


def block(a, b, c, d, top):
    return tuple(x | y << top for x,y in (*zip(a,c), *zip(b,d)))


def all_matrices(n):
    return list(product(range(1 << n), repeat=n))


def four_shears():
    checked = 0
    for m in (1,2):
        arrays = all_matrices(m)
        linear = [a for a in arrays if invert(a) is not None]
        eye = unit(m)
        zeros = (0,)*m
        counts = Counter()
        for c in linear:
            for b in arrays:
                s = add(eye, mul(b,c))
                s_inv = invert(s)
                if s_inv is None:
                    continue
                p = add(eye, mul(c,mul(s_inv,b)))
                assert p == mul(c,mul(s_inv,invert(c)))
                for a,d in product(arrays,repeat=2):
                    factors = (block(eye,a,zeros,eye,m), block(eye,zeros,b,eye,m),
                               block(eye,c,zeros,eye,m), block(eye,zeros,d,eye,m))
                    g = unit(2*m)
                    for x in factors:
                        g = mul(g,x)
                    top_right = tuple(x & ((1 << m)-1) for x in g[m:])
                    bottom_left = tuple(x >> m for x in g[:m])
                    assert top_right == add(c,mul(a,s)) and bottom_left == add(b,mul(s,d))
                    counts[g] += 1
                    checked += 1
        chart_size = len(arrays)**2 * len(linear)**2
        l2 = Fraction(chart_size * sum(x*x for x in counts.values()), sum(counts.values())**2)
        orbits = {min(mul(u,mul(v,invert(u))) for u in linear) for v in linear}
        assert l2 == len(orbits)
    return checked


def odd_projection():
    rng = Random(1121)
    successes = 0
    for n in (1,3,5):
        for _ in range(500):
            full = tuple(rng.randrange(1 << (n+1)) for _ in range(n+1))
            inv = invert(full)
            if inv is None:
                continue
            actual = invert(tuple(x % (1 << n) for x in full[:n]))
            assert (actual is not None) == bool(inv[-1] >> n)
            if actual is not None:
                f = inv[-1] % (1 << n)
                projected = tuple(x % (1 << n) ^ (f if x >> n else 0) for x in inv[:n])
                assert projected == actual
                successes += 1
    return successes


def bordered_tests():
    rng = Random(1879)
    count = 0
    for n in range(1,9):
        for j,t in product(range(n+1),range(5)):
            for _ in range(9):
                u = tuple(rng.randrange(1 << n) for _ in range(t))
                v = tuple(rng.randrange(1 << t) for _ in range(n))
                r = n-j
                d = unit(n)[:r] + (0,)*j
                big = add(d, mul(u,v))
                u_top = tuple(x % (1 << r) for x in u)
                small = block((0,)*j, tuple(x >> r for x in u), v[r:],
                              add(unit(t),mul(v[:r],u_top)), j)
                assert (invert(big) is None) == (invert(small) is None)
                count += 1
    return count


def tree_tests():
    rng = Random(7293)
    count = 0
    for n in range(1,9):
        for _ in range(65):
            h = unit(n)
            for _ in range(8):
                i, k = rng.randrange(n), rng.randrange(n)
                if i != k:
                    h = tuple(x ^ h[k] if a == i else x for a,x in enumerate(h))
            columns = list(h)
            while rng.randrange(3) == 0:
                columns[rng.randrange(n)] ^= rng.randrange(1 << n)
            size = rng.randrange(n+1)
            sites = rng.sample(range(n), size)
            # A displayed single-coordinate diagonal defect chart, then both basis changes.
            left, right = [], []
            for _ in range(2):
                matrix = unit(size)
                for _ in range(7):
                    if size <= 1:
                        break
                    i,k = rng.sample(range(size),2)
                    matrix = tuple(x ^ matrix[k] if a == i else x for a,x in enumerate(matrix))
                (left if not left else right).extend(matrix)
            rank = rng.randrange(size+1)
            true_bottom = mul(left,mul(unit(size)[:rank]+(0,)*(size-rank),right))
            repaired = mul(left,right)
            z,zhat = [],[]
            for s in range(size):
                outside = rng.randrange(1 << n)
                for k in sites:
                    outside &= ~(1 << k)
                def expand(v):
                    return sum(((v >> a)&1) << k for a,k in enumerate(sites))
                z.append(outside ^ expand(true_bottom[s]))
                zhat.append(outside ^ expand(repaired[s]))
            actual = columns.copy()
            ref = list(h)
            for k,v,vhat in zip(sites,z,zhat):
                actual[k] = column_map(h,v)
                ref[k] = column_map(h,vhat)
            assert invert(ref) is not None
            # Verify the factored difference from parent masking and the column-block repair.
            for k in range(n):
                if k in sites:
                    a = sites.index(k)
                    assert actual[k]^ref[k] == column_map(h,z[a]^zhat[a])
                else:
                    assert actual[k]^ref[k] == columns[k]^h[k]
            count += 1
    return count


if __name__ == '__main__':
    print(f'{four_shears()} exact good blocks, {odd_projection()} successful odd projections, '
          f'{bordered_tests()} bordered determinants, {tree_tests()} repaired tree steps')
