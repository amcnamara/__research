"""Exact orbit sums and plane/line tests for odd-degree Gold-map incidence."""
from itertools import product
from random import Random


class Field:
    def __init__(self, degree, modulus):
        self.s = degree
        self.q = 1 << degree
        self.modulus = modulus

    def mul(self, a, b):
        v = 0
        while b:
            if b & 1:
                v ^= a
            b >>= 1
            a <<= 1
            if a & self.q:
                a ^= self.modulus
        return v

    def power(self, a, n):
        v = 1
        while n:
            if n & 1:
                v = self.mul(v, a)
            a = self.mul(a, a)
            n >>= 1
        return v

    def trace(self, a):
        v = 0
        for _ in range(self.s):
            v ^= a
            a = self.mul(a, a)
        assert v in (0, 1)
        return v


def gauss(f, n):
    basis = [1 << i for i in range(n)]
    def polar(x, y):
        return f(x ^ y) ^ f(x) ^ f(y)
    value = 1
    while basis:
        pair = next(((x, y) for i, x in enumerate(basis) for y in basis[i+1:]
                     if polar(x, y)), None)
        if pair is None:
            return 0 if any(f(x) for x in basis) else value << len(basis)
        x, y = pair
        value *= -2 if f(x) and f(y) else 2
        basis = [z ^ (x if polar(z, y) else 0) ^ (y if polar(z, x) else 0)
                 for z in basis if z != x and z != y]
    return value


def val(k, matrix, x):
    v = 0
    for i, row in enumerate(matrix):
        a = k.mul(x[i], x[i])
        for j, c in enumerate(row):
            v ^= k.mul(c, k.mul(a, x[j]))
    return v


def orbit_count(k, matrix):
    d = len(matrix)
    def f(bits):
        x = [(bits >> (k.s*i)) % k.q for i in range(d)]
        return k.trace(val(k, matrix, x))
    s = gauss(f, k.s*d)
    return (k.q**d + (k.q-1)*s) // k.q


def affine_count(k, matrix):
    base = [r[1:] for r in matrix[1:]]
    return (orbit_count(k, matrix)-orbit_count(k, base)) // (k.q-1)


def strip(p):
    p = list(p)
    while p and not p[-1]:
        p.pop()
    return tuple(p)


def add(p, q):
    return strip([(p[i] if i < len(p) else 0) ^ (q[i] if i < len(q) else 0)
                  for i in range(max(len(p), len(q)))])


def mul(k, p, q):
    if not p or not q:
        return ()
    out = [0] * (len(p)+len(q)-1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i+j] ^= k.mul(a, b)
    return strip(out)


def rem(k, p, q):
    inv = k.power(q[-1], k.q-2)
    while len(p) >= len(q):
        scale = k.mul(p[-1], inv)
        p = add(p, (0,)*(len(p)-len(q)) + tuple(k.mul(scale, x) for x in q))
    return p


def gcd(k, p, q):
    while q:
        p, q = q, rem(k, p, q)
    if not p:
        return p
    return tuple(k.mul(x, k.power(p[-1], k.q-2)) for x in p)


def evalp(k, p, x):
    acc = 0
    for c in reversed(p):
        acc = k.mul(acc, x) ^ c
    return acc


def roots(k, p):
    if not p:
        raise ValueError("zero polynomial has the whole field as roots")
    y = (0, 1)
    for _ in range(k.s):
        y = rem(k, mul(k, y, y), p)
    g = gcd(k, p, add(y, (0, 1)))
    parts = [g] if len(g) > 1 else []
    for i in range(k.s):
        if all(len(f) == 2 for f in parts):
            break
        y = (0, 1 << i)
        tr = ()
        for _ in range(k.s):
            tr = add(tr, y)
            y = rem(k, mul(k, y, y), g)
        next_parts = []
        for f in parts:
            for t in (tr, add(tr, (1,))):
                d = gcd(k, f, t)
                if len(d) > 1:
                    next_parts.append(d)
        parts = next_parts
    assert all(len(f) == 2 for f in parts)
    return [f[0] for f in parts]


def polys(matrix):
    """A bivariate affine cubic as a list of coefficients in F[X] by powers of Y."""
    mon = [(0, 0), (1, 0), (0, 1)]
    data = [[0]*4 for _ in range(4)]
    for i, (a, b) in enumerate(mon):
        for j, (c, d) in enumerate(mon):
            data[2*b+d][2*a+c] ^= matrix[i][j]
    return strip([strip(x) for x in data])


def resultant(k, f, g):
    m, n = len(f)-1, len(g)-1
    if m < 0 or n < 0:
        return ()
    rows = []
    for p, shifts in ((f, n), (g, m)):
        for i in range(shifts):
            rows.append([p[t-i] if 0 <= t-i < len(p) else () for t in range(m+n)])
    sums = {0: (1,)}
    for row in rows:
        new = {}
        for mask, part in sums.items():
            for col, elem in enumerate(row):
                if elem and not mask >> col & 1:
                    key = mask | (1 << col)
                    new[key] = add(new.get(key, ()), mul(k, part, elem))
        sums = new
    return sums.get((1 << len(rows))-1, ())


def finite_plane(k, matrices):
    ps = [polys(m) for m in matrices]
    elim = resultant(k, ps[0], ps[1])
    if not elim:
        return None
    found = set()
    for x in roots(k, elim):
        g = ()
        for p in ps:
            g = gcd(k, g, strip([evalp(k, c, x) for c in p]))
        if not g:
            # A whole vertical fiber may be a common component.
            return None
        found.update((x, y) for y in roots(k, g))
    return found


def roots_in_directions(k, ps):
    common = ()
    for p in ps:
        common = gcd(k, common, strip(p))
    return k.q if not common else len(roots(k, common))


def test_linear_plane(k, rng):
    checks = 0
    for _ in range(60):
        ms = [[[rng.randrange(k.q) for _ in range(2)] for _ in range(2)]
              for _ in range(rng.randrange(1, 5))]
        b = [rng.randrange(k.q) for _ in ms]
        polys = [(m[0][0], m[0][1], m[1][0], m[1][1]) for m in ms]
        def cone(ps):
            return roots_in_directions(k, ps) + all(not p[3] for p in ps)
        if any(b):
            pivot = next(i for i, v in enumerate(b) if v)
            comb = [tuple(k.mul(b[pivot], u) ^ k.mul(b[i], v)
                          for u, v in zip(p, polys[pivot])) for i, p in enumerate(polys)]
            got = cone(comb) - cone(polys)
        else:
            got = 1 + (k.q-1)*cone(polys)
        want = sum(all(val(k, m, t) == v for m, v in zip(ms, b))
                   for t in product(range(k.q), repeat=2))
        assert got == want
        checks += 1
    return checks


def test_factor(k):
    # Common parabola G=X²+Y+1 shared by YG and (Y+1)G.
    f = [[0, 0, 1], [0, 0, 1], [1, 0, 0]]
    g = [[1, 0, 0], [1, 0, 1], [1, 0, 0]]
    on_line = len(roots(k, (1, 0, 1)))
    got = affine_count(k, f) - k.q + on_line
    want = sum(val(k, f, (1, x, y)) == val(k, g, (1, x, y)) == 0
               for x, y in product(range(k.q), repeat=2))
    assert got == want == k.q


def cube_line(k, z):
    # Literal multiplication in k[a]/(a³+a+1), when 3 does not divide k.s.
    def multiply(a, b):
        c = [0]*5
        for i, p in enumerate(a):
            for j, q in enumerate(b):
                c[i+j] ^= k.mul(p, q)
        for u in (4, 3):
            c[u-3] ^= c[u]
            c[u-2] ^= c[u]
        return c[:3]
    x = [z, 1, 0]
    return multiply(multiply(x, x), x)


def test_shadow(k):
    assert k.s % 3
    for z in range(k.q):
        c, b, a = cube_line(k, z)
        one = b ^ k.mul(a, a)
        assert one == 1 and a == z and c ^ one == k.power(z, 3)
    # Binary output equations on the linear subspace recover all endpoints.
    for x in range(k.q):
        for y in range(k.q):
            def image(z):
                c, b, a = cube_line(k, z)
                one = b ^ k.mul(a, a)
                return (a ^ k.mul(x, one), c ^ one ^ k.mul(y, one))
            accepted = [z for z in range(k.q) if image(z) == (0, 0)]
            assert accepted == ([x] if y == k.power(x, 3) else [])
    return k.q**2


def main():
    rng = Random(5261)
    k = Field(3, 0b1011)
    sums = 0
    for d, repeat in [(1, 10), (2, 20), (3, 12)]:
        for _ in range(repeat):
            m = [[rng.randrange(k.q) for _ in range(d+1)] for _ in range(d+1)]
            assert affine_count(k, m) == sum(
                not val(k, m, (1, *z)) for z in product(range(k.q), repeat=d))
            sums += 1
    planes = 0
    for _ in range(100):
        ms = [[[rng.randrange(k.q) for _ in range(3)] for _ in range(3)] for _ in range(2)]
        actual = finite_plane(k, ms)
        if actual is not None:
            expected = {z for z in product(range(k.q), repeat=2)
                        if all(not val(k, m, (1, *z)) for m in ms)}
            assert actual == expected
            planes += 1
    test_factor(k)
    lines = test_linear_plane(k, rng)
    shadows = test_shadow(Field(5, 0b100101))
    print(f"{sums} affine orbit counts; {planes} finite plane eliminations; "
          f"one common conic; {lines} linear-plane direction counts; {shadows} line shadows")


if __name__ == "__main__":
    main()
