"""Recover a common value without finding the affine space on which it lives.

All vectors are binary, packed low bit first. The solver receives only
quadratic coefficients and a choice of field elements. The generating side
supplies a hidden flat for a controlled old word, not for general SAT.
"""

from collections import Counter
from dataclasses import dataclass
from random import Random


def support(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b


def dot(x, y):
    return (x & y).bit_count() & 1


def linear(rows, x):
    z = 0
    for i in support(x):
        z ^= rows[i]
    return z


def units(n):
    return [1 << i for i in range(n)]


def insert(basis, x):
    while x:
        i = x.bit_length() - 1
        if i in basis:
            x ^= basis[i]
        else:
            basis[i] = x
            return True
    return False


def span(vectors, initial=()):
    basis = {}
    for x in initial:
        insert(basis, x)
    return [x for x in vectors if insert(basis, x)]


def solve(n, equations):
    """A particular point and a basis of directions for rows (a, bit)."""
    basis = {}
    for x, b in equations:
        while x:
            i = x.bit_length() - 1
            if i in basis:
                row, c = basis[i]
                x ^= row
                b ^= c
            else:
                basis[i] = (x, b)
                break
        if not x and b:
            raise ValueError("inconsistent affine derivatives")

    def fill(x, constant):
        for i in sorted(basis):
            row, c = basis[i]
            x ^= (dot(x, row) ^ (c & constant)) << i
        return x

    return fill(0, 1), [fill(1 << i, 0) for i in range(n) if i not in basis]


def kernel(matrix):
    """Input columns, return preimages of zero."""
    basis = {}
    deps = []
    for j, col in enumerate(matrix):
        coeff = 1 << j
        while col:
            i = col.bit_length() - 1
            if i in basis:
                b, c = basis[i]
                col ^= b
                coeff ^= c
            else:
                basis[i] = col, coeff
                break
        if not col:
            deps.append(coeff)
    return deps


@dataclass
class Form:
    rows: list
    lin: int = 0
    const: int = 0

    def __post_init__(self):
        self.n = len(self.rows)
        self.polar = self.rows.copy()
        for i, row in enumerate(self.rows):
            for j in support(row):
                assert j > i
                self.polar[j] ^= 1 << i

    def __call__(self, x):
        return self.const ^ dot(self.lin ^ linear(self.rows, x), x)

    def __xor__(self, other):
        assert self.n == other.n
        return Form([a ^ b for a, b in zip(self.rows, other.rows)],
                    self.lin ^ other.lin, self.const ^ other.const)

    def restrict(self, base, cols):
        c = self(base)
        l = sum((self(base ^ x) ^ c) << i for i, x in enumerate(cols))
        rows = []
        for i, x in enumerate(cols):
            polar = linear(self.polar, x)
            rows.append(sum(dot(polar, cols[j]) << j for j in range(i + 1, len(cols))))
        return Form(rows, l, c)

    def extend(self, n):
        assert n >= self.n
        return Form(self.rows + [0] * (n - self.n), self.lin, self.const)


def gauss(f):
    """Return the sign bit or None for a vanishing sum."""
    out = f.const
    cols = units(f.n)
    while cols:
        x = cols.pop()
        a = linear(f.polar, x)
        j = next((i for i, y in enumerate(cols) if dot(a, y)), None)
        if j is None:
            if f(x) != f.const:
                return None
            continue
        y = cols.pop(j)
        b = linear(f.polar, y)
        out ^= (f(x) ^ f.const) & (f(y) ^ f.const)
        cols = [v ^ x * dot(v, b) ^ y * dot(v, a) for v in cols]
    return out


def value(f):
    b = gauss(f)
    if b is None or kernel(f.polar):
        raise ValueError("no full polar")
    return b


def pencil(h0, h1, modulus):
    # Restrict extension scalars to bits. The jth input block multiplies
    # a binary vector by s^j. Last power s^d reduces modulo modulus.
    n, d = h0.n, modulus.bit_length() - 1
    last = modulus ^ (1 << d)
    cols = []
    for j in range(d):
        for a, b in zip(h0.polar, h1.polar):
            b_part = b << ((j + 1) * n) if j + 1 < d else sum(b << (i*n) for i in support(last))
            cols.append((a << (j * n)) ^ b_part)
    rad = kernel(cols)
    return span((word >> (j * n)) & ((1 << n) - 1) for word in rad for j in range(d))


def reduce_flat(forms, modulus):
    """Use every coefficient of the extension radical at once."""
    log = []
    while True:
        n = forms[0].n
        lift = pencil(*forms[:2], modulus)
        if not lift:
            return forms, log
        origin, cols = solve(n, ((linear(f.polar, v), f(v) ^ f.const)
                                 for v in lift for f in forms))
        complement = span(cols, lift)
        if len(complement) + len(lift) != len(cols):
            raise ValueError("the forced directions conflict")
        log.append((n, len(lift), len(complement)))
        forms = [f.restrict(origin, complement) for f in forms]


def fitting(h0, h1):
    # In the regular pencil, iterate the preimage of the first form
    # under the second one. Generalized zero part, then its complement.
    n = h0.n
    nil = []
    while True:
        allowed = [linear(h0.polar, x) for x in nil]
        mask = (1 << n) - 1
        prev = nil
        nil = span(c & mask for c in kernel(h1.polar + allowed))
        if len(nil) == len(prev):
            break
    _, invertible = solve(n, [(linear(h0.polar, x), 0) for x in nil])
    if len(span(nil + invertible)) != n or len(nil + invertible) != n:
        raise ValueError("singular pencil")
    for f in (h0, h1):
        assert not any(dot(linear(f.polar, x), y) for x in nil for y in invertible)
    return nil, invertible


def nonsingular(h0, h1, fs):
    a, b = fitting(h0, h1)
    # Work in the new binary coordinates. The direct sum of the two
    # restrictions is a known form constant on the same hidden flat.
    f = h0.restrict(0, a)
    g = h1.restrict(0, b)
    value(f)
    value(g)
    n = len(a)
    full = Form(f.rows + [row << n for row in g.rows],
                f.lin ^ (g.lin << n), f.const ^ g.const)
    return full, [q.restrict(0, a + b) for q in fs], (len(a), len(b))


def read(full, f):
    zero, rest = fitting(full, f)
    # f|zero + f|rest has lost the constant, so restore it.
    return (f.const ^ value(f.restrict(0, rest)) ^ value(full.restrict(0, zero))
            ^ value((f ^ full).restrict(0, zero)))

def combination(fs, mask):
    f = Form([0] * fs[0].n)
    for j in support(mask):
        f = f ^ fs[j]
    return f


def regularize(fs, polynomials, modulus):
    n = fs[0].n
    d = modulus.bit_length() - 1
    # Variables in order y, u_0 .. u_(d-1), z_1 .. z_(d-1).
    total = 2 * d * n
    b0, b1 = [0] * total, [0] * total
    lin = 0
    for j in range(d):
        part = sum(((p >> j) & 1) << i for i, p in enumerate(polynomials))
        q = combination(fs, part)
        cur = n * (j + 1)
        lin ^= q.lin << cur
        for i in range(n):
            b0[i] ^= q.polar[i] << cur
            b0[cur + i] ^= q.rows[i] << cur
            if j:
                z = n * (d + j) + i
                b0[cur + i] ^= 1 << z
                b1[cur - n + i] ^= 1 << z
    return [Form(b0, lin), Form(b1)] + [f.extend(total) for f in fs]


def recover(fs, polynomials, modulus):
    packed = regularize(fs, polynomials, modulus)
    reduced, peeled = reduce_flat(packed, modulus)
    full, targets, split = nonsingular(*reduced[:2], reduced[2:])
    return sum(read(full, f) << j for j, f in enumerate(targets)), peeled, split


def planted(rng, k, answer, singular):
    # A pair for every nonzero k-bit vector. T is multiplication by
    # a primitive element, so lambda and lambda T are independent.
    poly = {2: 7, 3: 11}[k]
    count = (1 << k) - 1
    n = 2 * count + singular
    free = units(count) + [1 << j for j in range(2 * count, n)]
    fs = []
    for j in range(k):
        l = 0
        rows = [0] * n
        for i in range(count):
            v = i + 1
            tv = v << 1
            if tv >> k:
                tv ^= poly
            if (v >> j) & 1:
                rows[i] = 1 << (i + count)
            if (tv >> j) & 1:
                l |= 1 << (i + count)
        g = Form(rows, l, (answer >> j) & 1)
        plane = g.restrict(0, free)
        assert not any(plane.rows) and not plane.lin
        fs.append(g)
    if singular:
        # Remaining directions e lie in the common radical. Pair one
        # of them with a v direction to force a derivative equation.
        lifted = fs[0].rows.copy()
        lifted[count] ^= 1 << (2 * count)
        fs[0] = Form(lifted, fs[0].lin, fs[0].const)
    cols = units(n)
    for _ in range(15 * n):
        i, j = rng.sample(range(n), 2)
        cols[i] ^= cols[j]
    assert not kernel(cols)
    shift = rng.getrandbits(n)
    return [f.restrict(shift, cols) for f in fs]


def affine_trials():
    """Each dimension up to 9, including all-constant systems and odd radicals."""
    rng = Random(1881)
    checked = multi = 0
    for n in range(2, 10):
        for r in range(n//2 + 1):
            # Dimension n-r for the flat. Start with free coordinates,
            # put all alternating terms into pairs using a nonfree one.
            built = []
            base = rng.getrandbits(n)
            cols = units(n)
            for _ in range(n*n):
                i, j = rng.sample(range(n), 2)
                cols[i] ^= cols[j]
            for j in range(4):
                upper = [0]*n
                if j:
                    for i in range(n):
                        upper[i] = rng.getrandbits(r) << (n-r)
                        upper[i] &= ~((1 << (i+1))-1)
                else:
                    for i in range(r):
                        upper[i] = 1 << (n-r+i)
                built.append(Form(upper, rng.getrandbits(r) << (n-r), rng.randrange(2)))
            wanted = sum(f.const << i for i, f in enumerate(built))
            fs = [f.restrict(base, cols) for f in built]
            # A supplied maximizing coefficient.
            assert len(kernel(fs[0].polar)) == n-2*r
            guess, log, _ = recover(fs, [1, 0, 0, 0], 7)
            assert guess == wanted
            checked += 1
            multi += int(len(log) > 1)
    print("affine trials", checked, "multiple radical stages", multi)
    assert multi


def cancelled():
    # F(u,v)=(u.v,u) has many large fibers. At scalar coefficient
    # one for u.v, normalized signs are always positive.
    n = 5
    joint, erased = Counter(), Counter()
    for x in range(1 << n):
        for y in range(1 << n):
            joint[dot(x, y), x] += 1
        signs = [sum((1 - 2*(dot(u, v)^dot(u, p)))
                     for u in range(1 << n) for v in range(1 << n))
                 for p in range(1 << n)]
        assert set(signs) == {1 << n}
        erased[sum(a*(1-2*dot(p, x)) for p, a in enumerate(signs))] += 1
    assert Counter(joint.values()) == {16: 62, 32: 1}
    assert erased == {0: 31, 1024: 1}
    print("deficit one", sorted(Counter(joint.values()).items()), sorted(erased.items()))


def main():
    rng = Random(3033)
    for n in range(1, 8):
        for _ in range(10):
            q = Form([rng.getrandbits(n) & ~((1 << (i+1)) - 1) for i in range(n)],
                     rng.getrandbits(n), rng.randrange(2))
            total = sum(1 - 2 * q(x) for x in range(1 << n))
            assert gauss(q) == (None if not total else int(total < 0))
    print("70 signs by direct sum")
    for k in (2, 3):
        for singular in (0, 2):
            sizes = Counter()
            logs = set()
            for answer in range(1 << k):
                fs = planted(rng, k, answer, singular)
                for j in range(1, 1 << k):
                    scalar = combination(fs, j)
                    sizes[scalar.n - len(kernel(scalar.polar)), gauss(scalar)] += 1
                    if not singular:
                        assert gauss(scalar) is None
                if not singular and k == 2:
                    hist = Counter(sum(f(w) << j for j, f in enumerate(fs))
                                   for w in range(1 << fs[0].n))
                    assert set(hist.values()) == {16}
                got, peeled, split = recover(fs, units(k), {2: 7, 3: 11}[k])
                assert got == answer, (k, singular, answer, got)
                logs.add((tuple(peeled), split))
                # Use the resulting proposal to predict each requested
                # address bit. A fresh uniform bit gives mean zero.
                for p in range(1 << k):
                    assert dot(p, got) == dot(p, answer)
            print("word bits", k, "extra", singular, "scalar ranks/signs", sorted(sizes.items(), key=str),
                  "peeled, regular split", sorted(logs))


if __name__ == "__main__":
    main()
    affine_trials()
    cancelled()
