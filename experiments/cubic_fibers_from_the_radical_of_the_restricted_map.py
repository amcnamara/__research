"""Check the fibers of the activated Boolean map directly in the output space.

Reading assumes the signed input promise. It takes only the ambient size
and packed public coefficient vectors from f7ab6ef3f. Tests use full tables
at 18 bits and affine-coset equality thereafter.
"""

from collections import Counter
from itertools import combinations
from math import comb
from random import Random


def support(w):
    while w:
        p = w & -w
        yield p.bit_length() - 1
        w ^= p


def add(columns, mask):
    s = 0
    for i in support(mask):
        s ^= columns[i]
    return s


def apply(rows, word):
    return sum(((r & word).bit_count() & 1) << i for i, r in enumerate(rows))


def pack(images, stride):
    return sum(z << (i * stride) for i, z in enumerate(images))


def span(cols):
    w = [0]
    for x in cols:
        w.extend([a ^ x for a in w])
    return w


class Space:
    """Low pivots with a section. Xor reduction gives a quotient map."""

    def __init__(self, cols=()):
        self.rows = {}
        self.null = []
        for i, x in enumerate(cols):
            z, t = self.split(x)
            if z:
                self.rows[z & -z] = (z, (1 << i) ^ t)
            else:
                self.null.append((1 << i) ^ t)
        self.basis = [x for x, _ in self.rows.values()]

    def split(self, x):
        tail, t = 0, 0
        while x:
            lead = x & -x
            if lead in self.rows:
                y, q = self.rows[lead]
                x ^= y
                t ^= q
            else:
                x ^= lead
                tail |= lead
        return tail, t

    def reduce(self, x):
        return self.split(x)[0]

    def __len__(self):
        return len(self.rows)


def kernel(domain, f):
    return [add(domain, w) for w in Space(map(f, domain)).null]


def complement(domain, sub):
    space = Space(sub)
    q = Space(space.reduce(x) for x in domain)
    return [add(domain, c) for _, c in q.rows.values()]


class Map:
    """Transpose the public rows once. Use upper triangular coefficients."""

    def __init__(self, N, rows):
        self.N = N
        self.h = len(rows)
        self.origin = apply(rows, 1)
        self.lin = [apply(rows, 2 << i) for i in range(N)]
        self.pair = [[0] * N for _ in range(N)]
        for i, j in combinations(range(N), 2):
            self.pair[i][j] = self.pair[j][i] = apply(rows, 1 << (1 + N + i * N + j))

    def __call__(self, x):
        y = self.origin ^ add(self.lin, x)
        for i, j in combinations(support(x), 2):
            y ^= self.pair[i][j]
        return y

    def contraction(self, x):
        return [add(col, x) for col in self.pair]

    def full(self):
        """Independent evaluation by subset sums."""
        n = self.N
        T = [0] * (1 << n)
        T[0] = self.origin
        for i in range(n):
            T[1 << i] = self.lin[i]
            for j in range(i):
                T[(1 << i) | (1 << j)] = self.pair[j][i]
        for i in range(n):
            step = 1 << i
            for w in range(step, 1 << n, 2 * step):
                for j in range(w, w + step):
                    T[j] ^= T[j - step]
        return T


class Reading:
    def __init__(self, N, rows):
        n = 3
        while 3 + n + comb(n, 2) + 9 * comb(n, 3) < N:
            n += 1
        p, t = comb(n, 2), comb(n, 3)
        if N != 3 + n + p + 9 * t:
            raise ValueError("size")
        self.n = n
        self.F = F = Map(N, rows)
        self.linear = sum(1 << i for i, row in enumerate(F.pair) if len(Space(row)) >= N - 2)
        units = [1 << i for i in range(N)]
        self.K = K = kernel(units, lambda x: (x & self.linear).bit_count() % 2)
        self.columns = {x: F.contraction(x) for x in K}

        def B(x, y):
            if x not in self.columns:
                self.columns[x] = F.contraction(x)
            return add(self.columns[x], y)

        self.B = B
        self.U = U = Space(B(x, y) for x, y in combinations(K, 2))

        def all_at(y):
            return pack((B(x, y) for x in K), F.h)

        self.R = R = kernel(K, all_at)
        self.A = A = Space(v for y in R for v in F.contraction(y) if v)
        assert len(U) == 1 + p + t and len(A) == len(R) == n - 1 + 9 * t
        assert len(Space(A.basis + U.basis)) == len(A) + len(U)
        # Project before taking the kernel. A late pair or triple can
        # also change a linear activation even on the correct slice.
        J = Space(A.reduce(F(y) ^ F(0)) for y in R)
        self.slack = [add(R, w) for w in J.null]
        assert len(J) == n - 1 + t and len(self.slack) == 8 * t
        self.bit = int(bool(F(self.slack[0]) ^ F(0)))
        self.c = c = (self.linear & -self.linear) * self.bit
        assert not any(F(c ^ y) ^ F(c) for y in self.slack)
        (self.d,) = kernel(K, lambda y: pack((U.reduce(v) for v in self.columns[y]), F.h))
        early = Space(A.basis + J.basis + [B(x, self.d) for x in K])
        self.prefix = K0 = kernel(K, lambda y: pack((early.reduce(B(x, y)) for x in K), F.h))
        assert len(K0) == N - n
        self.late = Space(B(x, y) for x, y in combinations(K0, 2))
        self.L = L = kernel(K0, self.final)
        assert len(L) == N - n - 1
        self.old = complement(K, L)
        # Only one simple alternating form survives on L.
        assert len(Space(B(x, y) for x, y in combinations(L, 2))) == 1
        self.inside = kernel(L, lambda y: pack((B(x, y) for x in L), F.h))
        two = complement(L, self.inside)
        if len(two) != 2:
            raise ValueError("anchor dimension")
        self.pins = span(two)
        self.coords = Space(self.L + self.old)

    def project(self, x):
        rest, coords = self.coords.split(x ^ self.c)
        if rest:
            raise ValueError("outside center slice")
        return coords >> len(self.L)

    def lift(self, t):
        x = self.section(t)
        if self.F(x):
            raise ValueError("forbidden old reading")
        return x

    def final(self, v):
        rank = len(Space(self.late.reduce(self.B(x, v)) for x in self.K))
        if rank == self.n - 1:
            return 1
        assert rank <= self.n - 3
        return 0

    def section(self, t):
        """A structural point including on a rejected old reading."""
        if not 0 <= t < 1 << self.n:
            raise ValueError("reading out of range")
        base = self.c ^ add(self.old, t)
        A, F = self.A, self.F
        found = []
        for z in self.pins:
            x = base ^ z
            h = F(x)
            linear = Space(A.reduce(h ^ F(x ^ y)) for y in self.inside)
            residue, w = linear.split(A.reduce(h))
            if not residue:
                point = x ^ add(self.inside, w)
                assert not A.reduce(F(point))
                assert len(linear.null) == len(self.slack)
                assert all(not A.reduce(F(point ^ y)) for y in self.slack)
                found.append(point)
        (point,) = found
        return point

    def cubics(self):
        """Vector coefficients in the ambient output names."""
        a = {}
        for degree in range(4):
            for term in combinations(range(self.n), degree):
                m = sum(1 << i for i in term)
                val = self.F(self.section(m))
                for q, v in a.items():
                    if q & m == q:
                        val ^= v
                a[m] = val
        return a


def packed_map(N, h, oracle):
    """Interpolate a value oracle on inputs of weight at most two."""
    zero = oracle(0)
    single = [oracle(1 << i) ^ zero for i in range(N)]
    rows = [(zero >> i) & 1 for i in range(h)]
    for i, x in enumerate(single):
        for j in support(x):
            rows[j] |= 2 << i
    for i, j in combinations(range(N), 2):
        z = oracle((1 << i) | (1 << j)) ^ zero ^ single[i] ^ single[j]
        for k in support(z):
            rows[k] |= (1 << (1 + N + i * N + j)) | (1 << (1 + N + j * N + i))
    return rows


def fresh(seed, active):
    """Three old bits. Generate outputs by values, with redundant public rows."""
    rng = Random(seed)

    def random_columns(n):
        cols = []
        while len(cols) < n:
            z = rng.randrange(1 << n)
            if Space(cols).reduce(z):
                cols.append(z)
        return cols

    N = 18
    coordinates = [2 * x + rng.randrange(2) for x in random_columns(N)]
    out = random_columns(21) + [0, 1, 2, 3]

    def direct(x):
        w = apply(coordinates, 1 + 2 * x)
        a, b, r, i, j, k, p, q, s, t = ((w >> n) & 1 for n in range(10))
        # (p,q,s) are the three pair labels. t is the triple label.
        linearized = (a, i, j, p, k, q, s, t)
        raw = [(a & b) ^ 1, p ^ (i & j), q ^ (i & k), s ^ (j & k), t ^ (p & k)]
        raw += [v & r for v in linearized]
        for m in range(8):
            literal = sum(linearized[m | z] for z in range(8) if not (m & z)) % 2
            raw.append((r & (w >> (10 + m))) ^ (int(m in active) * literal))
        return apply(out, pack(raw, 1))

    rows = packed_map(N, len(out), direct)
    check = Map(N, rows)
    for _ in range(50):
        x = rng.getrandbits(N)
        assert check(x) == direct(x)
    return N, rows, coordinates


def forbidden(n, v):
    return sum(
        1 << (8 * i + sum(((v >> j) & 1) << p for p, j in enumerate(triple)))
        for i, triple in enumerate(combinations(range(n), 3))
    )


def columns(images, h):
    return [sum(((x >> j) & 1) << i for i, x in enumerate(images)) for j in range(h)]


def equal(left, right):
    a, b = Space(left), Space(right)
    assert len(a) == len(b) and all(not a.reduce(y) for y in b.basis)


def inspect(r, coords, active):
    hidden = lambda x: apply(coords, (x << 1) | 1)
    n = r.n
    assert r.linear == coords[2] >> 1 and r.bit == coords[2] & 1
    tag = lambda w: (hidden(w) >> 3) & ((1 << n) - 1)
    assert all(tag(w) == tag(0) for w in r.L)
    assert hidden(r.d) ^ hidden(0) == (1 << 1)
    free_start = 3 + n + comb(n, 2) + comb(n, 3)
    equal([hidden(x) ^ hidden(0) for x in r.slack], [1 << j for j in range(free_start, r.F.N)])
    # Check the rank comparison on every coset of the common radical if small.
    # Otherwise sample a basis and check every contraction through it on the
    # first layer. The hidden last coordinate is used only as the answer key.
    rest = complement(r.prefix, r.R)
    trial = span(rest) if n <= 4 else [0] + rest
    assert all(r.final(y) == (tag(y) ^ tag(0)) >> (n - 1) for y in trial)
    pts = [r.section(t) for t in range(1 << n)]
    labels = [tag(x) for x in pts]
    masks = [forbidden(n, y) for y in labels]
    assert set(labels) == set(range(1 << n))
    coeff = r.cubics()
    images = [r.F(x) for x in pts]
    assert all(
        add(list(coeff.values()), sum(1 << j for j, m in enumerate(coeff) if t & m == m)) == v
        for t, v in enumerate(images)
    )
    equal(
        columns(images, r.F.h),
        [sum(((a >> z) & 1) << i for i, a in enumerate(masks)) for z in active],
    )
    enabled = sum(1 << i for i in active)
    accepted = sorted(y for y, v in zip(labels, images, strict=True) if v == 0)
    assert accepted == [y for y in range(1 << n) if not enabled & forbidden(n, y)]
    return pts, images, accepted


def original(r, rows, pts, images, delta=0):
    """Force a different transverse vector by a shear fixing the low slice."""
    from recovering_the_activated_cubic_system_from_one_hidden_map import recover

    assert (r.linear & delta).bit_count() % 2 == 0
    if delta:

        def g(w):
            return r.F(w ^ delta) if (r.linear & w).bit_count() % 2 != r.bit else r.F(w)

        rows = packed_map(r.F.N, len(rows), g)
    ch = recover(r.F.N, rows)
    assert (ch.center, ch.offset) == (r.linear, r.bit)
    assert all(not ch.project(y) for y in r.L)
    names = [ch.project(w) for w in pts]
    assert sorted(names) == list(range(1 << r.n))
    masks, cubics = ch.cubics()
    reads = [apply(cubics, sum(1 << i for i, m in enumerate(masks) if m & t == m)) for t in names]
    equal(columns(images, r.F.h), columns(reads, len(cubics)))
    S = Space(r.slack)
    points = []
    second = ch.layers[1]
    equal(r.slack, [add(second.directions, t) for t in second.image.null])
    for t, w, v in zip(names, pts, images, strict=True):
        z = ch.complete(t)
        assert not S.reduce(w ^ z) and r.F(z) == v
        assert r.project(z) == r.project(w) == len(points)
        if not v:
            assert r.lift(len(points)) == w
        if not v:
            assert ch.lift(t) == z
        else:
            try:
                ch.lift(t)
            except ValueError:
                pass
            else:
                raise AssertionError("rejected word lifted")
        points.append(z)
    return names, points


def full(r, pts, images):
    """Directly evaluate every physical word, every allowed slicing direction."""
    T = r.F.full()

    def B(x, y):
        return T[x ^ y] ^ T[x] ^ T[y] ^ T[0]

    odd = [i for i in range(len(T)) if (i & r.linear).bit_count() % 2]
    E = [B(odd[0], y) for y in r.R]
    equal(E, r.A.basis)
    for v in odd:
        assert all(B(v, y) == a for y, a in zip(r.R, E, strict=True))
        assert not r.U.reduce(B(v, r.d))
    A, U = set(span(r.A.basis)), set(span(r.U.basis))
    struct = {i for i, v in enumerate(T) if v in A and (i & r.linear).bit_count() % 2 == r.bit}
    actual = {i for i, v in enumerate(T) if not v}
    free = span(r.slack)
    want = {x ^ s: v for x, v in zip(pts, images, strict=True) for s in free}
    assert len(struct) == len(want) == 2048 and set(want) == struct
    assert all(T[w] == v for w, v in want.items())
    assert actual == {x for x in struct if T[x] in U}
    # An arbitrary radical shift on the low side can change the activation part.
    leak = sum(B0 not in U for y in span(r.R) if (B0 := T[r.c ^ y] ^ T[r.c]))
    assert all(
        (T[i] ^ T[i ^ r.slack[0]] == 0) == ((r.linear & i).bit_count() % 2 == r.bit)
        for i in range(len(T))
    )
    return len(odd), len(actual), leak


def variants(r, rows, pts, images):
    units = [1 << i for i in support(r.linear)]
    chosen = set(units)
    rng = Random(9120)
    for _ in range(7):
        chosen.add(units[0] ^ add(r.K, rng.getrandbits(len(r.K))))
    readings = set()
    sections = set()
    for e in sorted(chosen):
        names, words = original(r, rows, pts, images, e ^ units[0])
        readings.add(tuple(names))
        sections.add(tuple(words))
    return len(chosen), len(readings), len(sections)


def corrections():
    """A constant on the anchored slice can reverse the whole answer."""
    from check_mixing_the_affine_information_in_a_fixed_polar_map import hidden

    N, rows, coords = hidden(3, {0}, 473)
    ref = Reading(N, rows)
    pts, images, _ = inspect(ref, coords, {0})
    a, b, r = coords[:3]
    (z,) = set(images) - {0}
    assert not ref.A.reduce(z)
    fixed = span([r, a ^ 1, b ^ 1])
    for h in fixed + [a]:
        altered = [f ^ (h if z >> j & 1 else 0) for j, f in enumerate(rows)]
        q = Reading(N, altered)
        assert (q.linear, q.bit, q.L, q.slack) == (ref.linear, ref.bit, ref.L, ref.slack)
        assert [q.section(i) for i in range(8)] == pts
        assert [q.F(x) for x in pts] == ([y ^ z for y in images] if h == a else images)
    # Full affine annihilator of the structural section and all free translates.
    annihilator = kernel(
        [1 << i for i in range(N + 1)],
        lambda u: apply([2 * x + 1 for x in pts] + [2 * x for x in ref.slack], u),
    )
    assert set(span(annihilator)) == set(fixed)
    print("same polars", len(fixed), "invisible; extra anchor reverses seven to one")


def marker_scope(stop):
    """Only compare original outputs at anchored words and the changed rows.
    The fixture supplies the large inverse. There is no recognition call.
    """
    from check_the_affine_origin_on_a_guarded_activation_map import guard, writer

    n, enabled, z = guard(3, set(range(stop)))
    N, names, rows = writer(n, enabled, set(), 1947)
    n2, names2, other = writer(n, enabled, {z}, 1947)
    assert n == 8 and N == n2 == 543 and names == names2
    a, _, r = names[:3]
    diff = [u ^ v for u, v in zip(rows, other, strict=True)]
    assert set(diff) == {0, a ^ r ^ 1}
    changed = sum(int(bool(v)) << j for j, v in enumerate(diff))
    transposed = Space(apply(names, 2 << i) for i in range(N))
    assert len(transposed) == N

    def inverse(y):
        return transposed.split(y)[1]

    def values(x):
        triangle = sum((x >> (j + 1)) << (N * j + j + 1) for j in support(x) if j < N - 1)
        return apply(rows, 1 | (x << 1) | (triangle << (N + 1)))

    origin = apply(names, 1)
    mark = inverse(1 << (N - 8 * comb(n, 3) + z))
    e = inverse(4)
    assert changed == values(0) ^ values(e) ^ values(mark) ^ values(mark ^ e)
    on = []
    for old in range(1 << n):
        y = 3 | (old << 3)
        q = 3 + n
        for size in (2, 3):
            for subset in combinations(range(n), size):
                y |= int(all(old >> i & 1 for i in subset)) << q
                q += 1
        w = inverse(y ^ origin)
        assert apply(names, 1 | (w << 1)) == y
        assert not apply(diff, 1 | (w << 1))
        if not values(w):
            on.append(old)
    # The perturbation is generally visible before either anchor bit is fixed.
    assert apply(diff, 1 | (inverse(origin) << 1)) == changed
    assert len(on) == (43 if stop == 7 else 32)
    print("marker", stop, N, len(rows), changed.bit_count(), len(on), N - q)


def main():
    from check_mixing_the_affine_information_in_a_fixed_polar_map import hidden, mark

    count = Counter()
    for seed in (473, 91):
        for m in range(256):
            active = set(support(m))
            N, rows, coords = hidden(3, active, seed)
            r = Reading(N, rows)
            pts, images, accepted = inspect(r, coords, active)
            original(r, rows, pts, images)
            count[len(accepted)] += 1
            if m in (0, 1, 127, 255):
                print(
                    "public", seed, m, r.bit, full(r, pts, images), variants(r, rows, pts, images)
                )
    print("small", dict(sorted(count.items())))
    for seed in (113, 214):
        for m in (1, 65, 254, 255):
            active = set(support(m))
            N, rows, coords = fresh(seed, active)
            r = Reading(N, rows)
            pts, images, accepted = inspect(r, coords, active)
            print("own", seed, m, r.bit, full(r, pts, images), variants(r, rows, pts, images))
    for seed in (473, 91):
        for head in (0, 8):
            active = mark(4, head)
            N, rows, coords = hidden(4, active, seed)
            r = Reading(N, rows)
            pts, images, accepted = inspect(r, coords, active)
            assert accepted == ([8] if head else [])
            print("four", seed, head, r.bit, len(r.slack), accepted, variants(r, rows, pts, images))
    N, rows, coords = hidden(5, {1}, 1917)
    r = Reading(N, rows)
    pts, images, accepted = inspect(r, coords, {1})
    original(r, rows, pts, images)
    assert len(accepted) == 28
    print("five", r.bit, len(accepted), len(r.slack))
    corrections()
    for stop in (7, 8):
        marker_scope(stop)


if __name__ == "__main__":
    main()
