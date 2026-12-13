"""Necessary conditions at either pin of a reachable short syndrome.

Binary affine expressions have constant bit 0 and independent bits 1,2,...
The Gram screen uses exact rational arithmetic with a fixed rounding grid.
The caller validates the tensor chart before invoking these operations.
"""

from fractions import Fraction as F
from itertools import combinations, product


def reduce_binary(expr, basis):
    while expr > 1:
        row = basis.get(expr.bit_length())
        if row is None:
            break
        expr ^= row
    return expr


def extend_binary(basis, constraints):
    for expr in constraints:
        r = reduce_binary(expr, basis)
        if r == 1:
            return False
        if r:
            basis[r.bit_length()] = r
    return True


def pin_tests(tensor, marker, value):
    """Necessary local tables or None. Marker and tensor use shared parameters."""
    basis = {}
    if not extend_binary(basis, [marker ^ value]):
        return None
    n = max(max(u) for u in tensor)+1
    ix = range(n)

    def constraints(probe):
        for i, bit in probe:
            yield tensor[i, i, i] ^ bit
            for j, k in product(ix, repeat=2):
                yield tensor[i, j, k] ^ (tensor[j, j, k] if bit else 0)

    fixed = {}
    while True:
        inferred = {}
        tables = {}
        for r in range(1, min(3, n)+1):
            for scope in combinations(ix, r):
                good = [v for v in product(range(2), repeat=r)
                        if extend_binary(basis.copy(), constraints(zip(scope, v)))]
                if not good:
                    return None
                tables[scope] = good
                for pos, i in enumerate(scope):
                    if len({v[pos] for v in good}) == 1:
                        bit = good[0][pos]
                        if inferred.setdefault(i, bit) != bit:
                            return None
        if inferred == fixed:
            return tables
        if not extend_binary(basis, constraints(inferred.items())):
            return None
        fixed = inferred


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def relations(good):
    """All linear dependencies on 1, first and square-free second moments."""
    basis = {}
    for v in good:
        a = list(map(F, [1, *v, *(x*y for x, y in combinations(v, 2))]))
        for j, row in basis.items():
            a = [x-a[j]*y for x, y in zip(a, row)]
        if any(a):
            j = next(i for i, x in enumerate(a) if x)
            basis[j] = [x/a[j] for x in a]
    for j in range(len(a)):
        if j in basis:
            continue
        b = [F(i == j) for i in range(len(a))]
        for k in reversed(basis):
            b[k] = -dot(basis[k], b)
        yield b


def equations(tables, r):
    def row(*terms):
        x = [F(0)]*(r*r)
        for i, j, c in terms:
            x[i*r+j] += c
        return x

    yield row((0, 0, 1)), F(1)
    for i in range(1, r):
        yield row((i, i, 1), (0, i, -1)), F(0)
    for i, j in combinations(range(r), 2):
        yield row((i, j, 1), (j, i, -1)), F(0)
    for sites, good in tables.items():
        ids = [i+1 for i in sites]
        positions = [(0, 0), *((i, i) for i in ids), *combinations(ids, 2)]
        for b in relations(good):
            yield row(*[(i, j, c) for (i, j), c in zip(positions, b)]), F(0)


def orthogonal(tables, r, total=None):
    """Gram-Schmidt also checks consistency of dependent equations."""
    rows = []
    def augmented():
        yield from equations(tables, r)
        if total is not None:
            support, value = total
            row = [F(0)]*(r*r)
            for item in support:
                i, bit = (item, 1) if isinstance(item, int) else item
                assert 0 <= i < r-1 and bit in (0, 1)
                row[(r+1)*(i+1)] += 2*bit-1
                value -= 1-bit
            yield row, F(value)

    for a, b in augmented():
        for u, v, square in rows:
            coeff = dot(a, u)/square
            if coeff:
                a = [x-coeff*y for x, y in zip(a, u)]
                b -= coeff*v
        if any(a):
            rows.append((a, b, dot(a, a)))
        elif b:
            return None
    return rows


def direction(matrix):
    """A rational negative direction or None, by symmetric elimination."""
    if not matrix:
        return None
    row, *rest = matrix
    a, b = row[0], row[1:]
    if a < 0:
        return [F(1)]+[F(0)]*len(b)
    if not a and any(b):
        j = next(i for i, x in enumerate(b) if x)
        v = [F(0)]*len(b)
        v[j] = F(1)
        return [-(rest[j][j+1]+1)/(2*b[j]), *v]
    sub = [[x-u*y/a if a else x for x, y in zip(r[1:], b)]
           for u, r in zip(b, rest)]
    v = direction(sub)
    if v is not None:
        return [-dot(v, b)/a if a else F(0), *v]
    return None


def gram_screen(tables, r, stats, *, total=None):
    """False certifies rejection. True is inconclusive."""
    if tables is None:
        stats['failure'] = 'local'
        return False
    rows = orthogonal(tables, r, total)
    if rows is None:
        stats['failure'] = 'linear'
        return False
    denom = 2*r*r
    grid = 16*r*r*denom**2
    x = [F(0)]*(r*r)
    for step in range(1, 2*r*r*denom**2+2):
        stats['steps'] = step
        for a, b, square in rows:
            scale = (b-dot(x, a))/square
            if scale:
                x = [y+scale*z for y, z in zip(x, a)]
        v = direction([[x[i*r+j]+F(i == j, denom) for j in range(r)] for i in range(r)])
        if v is None:
            return True
        p = [a*b for a, b in product(v, repeat=2)]
        scale = -dot(x, p)/dot(p, p)
        assert scale > 0
        if sum(dot(a, p)**2/square for a, _, square in rows) == dot(p, p):
            stats['failure'] = 'fixed negative direction'
            return False
        # Project before rounding, even on an infeasible instance.
        x = [F(round((y+scale*z)*grid), grid) for y, z in zip(x, p)]
        if dot(x, x) > 4*r*r:
            stats['failure'] = 'norm'
            return False
    stats['failure'] = 'iterations'
    return False
