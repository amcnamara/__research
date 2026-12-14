"""Independent point-space tests of degree preservation on pinned quadratics.

Run with Python 3.11+. The largest literal check has 4,096 truth columns.
A set/function is a Python integer whose bit at a point is the value there.
"""
from functools import lru_cache
from itertools import product
from random import Random
from weighting_translations_across_public_quadratic_pins import quad as source_quad, translations


def rank(vs):
    piv = {}
    for x in vs:
        while x:
            i = x.bit_length()
            if i not in piv:
                piv[i] = x
                break
            x ^= piv[i]
    return len(piv)


def cube(n):
    return (1 << (1 << n))-1


@lru_cache(None)
def mon(n):
    out = [cube(n)]
    for j in range(n):
        col = sum(1 << i for i in range(1 << n) if i >> j & 1)
        out.extend([f & col for f in out])
    return out


def masks(n, d):
    return [v for j, v in enumerate(mon(n)) if j.bit_count() <= d]


def zeros(n, rows):
    y = cube(n)
    for _, r in rows:
        y &= ~r
    return y


def errors(n, rows, e):
    y = zeros(n, rows)
    gap = []
    for d in range(1, n+2):
        V = masks(n, d)
        M = [r & f for deg, r in rows for f in masks(n, d+e-deg)]
        gap.append(rank(M+V)-rank(M)-rank(f & y for f in V))
    return gap


def loss(n, rows, x):
    y = zeros(n, rows)

    def dim(y, d):
        return rank(f & y for f in masks(n, d))
    return [dim(y, d)-dim(y & x, d)-dim(y & ~x, d-1) for d in range(1, n+2)]


def pull(rows, n, fn):
    return [(deg, sum(((r >> fn(i)) & 1) << i for i in range(1 << n))) for deg, r in rows]


def quad(n=6, off=0):
    a = mon(n)
    return a[0] ^ a[3 << off] ^ a[12 << off] ^ a[48 << off]


def leading(v):
    while v:
        u = v & -v
        yield u.bit_length()-1
        v ^= u


def anf(n, r):
    for i in range(n):
        r ^= (r << (1 << i)) & mon(n)[1 << i]
    return r


def charts(n, seed):
    rng = Random(seed)
    values = list(range(1 << n))
    shift = rng.randrange(1 << n)
    for _ in range(8*n):
        i, j = rng.sample(range(n), 2)
        values = [v ^ (((v >> j) & 1) << i) for v in values]
    return [v ^ shift for v in values]


def linked(bits):
    n = 12-len(bits)

    def physical(x):
        if len(bits) == 0:
            return x
        if len(bits) == 2:
            x = (x & 31) | ((x & ~31) << 1) | (bits[1] << 5)
        return (x << 1) | bits[0]
    orig = [(2, quad(12, k)) for k in (0, 6)] + [(2, (cube(12) ^ mon(12)[1]) & (cube(12) ^ mon(12)[64]))]
    C = charts(n, 923+n)
    E = [physical(x) for x in C]
    R = pull(orig, n, lambda x: E[x])
    counts = {(): 640, (1,): 448, (0,): 192, (1, 1): 256, (0, 0): 0, (0, 1): 192, (1, 0): 192}
    assert len(set(C)) == 1 << n
    assert zeros(n, R).bit_count() == counts[bits] and not any(errors(n, R, 2))
    print("pins", bits, "words", counts[bits], "allowance two exact")
    if n > 10:
        y = 0 if n == 12 else 6
        x = sum(((v >> y) & 1) << j for j, v in enumerate(E))
        assert sum(1 for _ in leading(anf(n, x) & ~1)) > 1
        assert not any(loss(n, R, x))
        defect = loss(n, R, cube(n) ^ x)
        want = {(): [1, 14, 59, 108, 59, 14, 1], (1,): [
            0, 4, 20, 36, 4], (0,): [10, 39, 72, 55, 14, 1]}[bits]
        assert defect == want+[0]*(len(defect)-len(want))
        print("opposite defects", defect)


def six():
    orig = [(2, quad())]
    assert zeros(6, orig).bit_count() == 28
    assert errors(6, orig, 1) == [0, 0, 8, 0, 0, 0, 0] and not any(errors(6, orig, 2))
    for b in (1, 0):
        x = mon(6)[1] ^ (cube(6) if not b else 0)
        nxt = pull(orig, 5, lambda t: ((t ^ (t >> 1) ^ 11) << 1) | b)
        assert zeros(5, nxt).bit_count() == (16 if b else 12)
        assert loss(6, orig, x) == [0, 0 if b else 4, 0, 0, 0, 0, 0]
        assert not any(errors(5, nxt, 2))
        for c in (1, 0):
            z = mon(5)[1] ^ (cube(5) if not c else 0)
            tail = pull(nxt, 4, lambda t: 2*t+c)
            assert zeros(4, tail).bit_count() == (10 if b and not c else 6)
            assert loss(5, nxt, z) == [0, 4*b*c, 0, 0, 0, 0]
            assert not any(errors(4, tail, 2))
    print("six bits 28, 16/12 and 10/6/6/6. Eight missing cubics at allowance one")


def poly(n, terms):
    return anf(n, sum(1 << i for i in terms))


def same_low(n, R):
    # No new low rows in the very first round of saturation.
    M = [r & v for k, r in R for v in masks(n, 3-k)]
    low = masks(n, 2)
    assert rank([r for _, r in R]) == rank(M)+len(low)-rank(M+low) == len(R)


def adverse():
    R = [(2, poly(7, L)) for L in (
        [0, 1, 2, 3, 5, 6, 9, 18, 32, 36, 65, 96],
        [0, 1, 3, 4, 6, 8, 9, 18, 20, 24, 33, 36, 48, 64, 66, 72, 96])]
    raw = {0: [1, 2, 4, 5, 6, 10, 17, 32], 1: [1, 2, 3, 4, 5, 12, 16, 17, 32],
           2: [1, 5, 9, 10], 3: [1, 3, 5, 6, 9, 10], 5: [0, 2, 4, 6, 8, 12],
           6: [1, 5, 16, 20], 8: [1, 3, 5, 9], 10: [1, 3, 9, 16, 17, 20],
           11: [4, 5, 16, 17], 13: [1, 2, 5, 6, 8, 10]}
    same_low(7, R)
    assert not any(errors(7, R, 2))
    A = pull(R, 6, lambda x: 2*x+1)
    B = pull(R, 6, lambda x: 2*x)
    same_low(6, B)
    assert (zeros(6, A).bit_count(), zeros(6, B).bit_count()) == (16, 8)
    assert not any(errors(6, A, 2)) and not any(errors(6, B, 3))
    assert errors(6, B, 2) == [1, 3, 0, 0, 0, 0, 0]
    hidden = poly(6, [0, 1, 2, 16, 32])
    assert not hidden & zeros(6, B)
    M3 = [r & m for _, r in B for m in masks(6, 1)]
    assert rank(M3+[hidden]) == rank(M3)+1
    W = {v: poly(6, L) for v, L in raw.items()}
    movement(R, A, B, W)
    assert any(moment(W, 1 << j) not in (0, cube(6)) for j in range(6))
    print("weak ten shifts: 24 to 8, missing linear and three degree-two dimensions")


def moment(W, t):
    p = 0
    for v, w in W.items():
        if v & t == t:
            p ^= w
    return p


def missing_second():
    R = [(2, poly(7, L)) for L in (
        [4, 6, 8, 9, 12, 17, 33, 34, 40, 48, 64, 66, 72],
        [3, 5, 8, 16, 17, 18, 33, 48, 66, 68, 72, 80])]
    # The hexadecimal entries are raw truth tables indexed by the six tail bits.
    W = {
        0: 0x99f0960000690f99,
        1: 0x50a0a05050a0a05,
        2: 0x30fccf03a965569a,
        3: 0x5500550055005500,
        4: 0x5500aa005500aa00,
        5: 0x4114144114414114,
        6: 0x7474de2121218b74,
        8: 0x95fc95030c650c9a,
        9: 0x2112122112212112,
        11: 0x50a0a05050a0a05,
        12: 0x69960000699600,
        13: 0x56cf563030a93056,
        14: 0xc0a9c0a959305930,
        16: 0x330033030033003,
        17: 0xf0f00000f0f00,
        18: 0x1d7b47212e487412,
        19: 0x81d4d481184d4d18,
        20: 0xa5005a00a5005a00,
        21: 0x5569c3005569c300,
        23: 0x9009900909900990,
        25: 0x417d7d4114282814,
        32: 0xa050050aa050050a,
        34: 0x141bd7272728e414,
        35: 0x5a05f0505a05f05,
        36: 0x821b28b1b1281b82,
        37: 0x1414414141411414,
        43: 0x99690f0099690f00,
        49: 0x112d1e22112d1e22,
        50: 0x505f0a05050a5f50,
    }
    A = pull(R, 6, lambda x: 2*x+1)
    B = pull(R, 6, lambda x: 2*x)
    same_low(7, R)
    same_low(6, B)
    assert (zeros(6, A).bit_count(), zeros(6, B).bit_count()) == (22, 14)
    assert not any(errors(7, R, 2)) and not any(errors(6, A, 2))
    assert errors(6, B, 2) == [0, 2, 0, 0, 0, 0, 0] and not any(errors(6, B, 3))
    assert loss(7, R, cube(7) ^ mon(7)[1]) == [0, 6, 3, 0, 0, 0, 0, 0]
    assert all(moment(W, 1 << j) in (0, cube(6)) for j in range(6))
    assert any(any(z.bit_count() == 2 for z in leading(anf(6, moment(W, t))))
               for t in range(64) if t.bit_count() == 2)
    movement(R, A, B, W)
    print("constant first moments: 36 to 14, two missing quadratics")


def movement(R, A, B, W):
    M6 = [r & m for _, r in R for m in masks(7, 4)]
    for v, w in W.items():
        assert all(t.bit_count() <= 2 for t in leading(anf(6, w)))
        assert not w & zeros(6, A) & ~zeros(6, pull(B, 6, lambda x: x ^ v))
        use = sum(((w >> x) & 1) << (2*x+1) for x in range(64))
        for _, r in R:
            diff = sum((((r >> x) ^ (r >> (x ^ (2*v+1)))) & 1) << x for x in range(128))
            assert rank(M6+[use & diff]) == rank(M6)
    assert moment(W, 0) == cube(6)


def explicit(r, flip):
    """Tail order Z then interleaved X_i,Y_i. Mask 1 shifts Z."""
    n = 1+2*r
    bit = mon(n)
    z = bit[1] ^ (cube(n) if flip else 0)
    weights = {flip: cube(n)}
    earlier = {flip: z}
    for i in range(r):
        x = 1 << (2*i+1)
        y = 2*x
        for shift, w in earlier.items():
            for delta in (0, x, y, x | y):
                u = shift | delta
                weights[u] = weights.get(u, 0) ^ w
        other = {x: cube(n) ^ bit[y], y: cube(n) ^ bit[x], x | y: bit[x] ^ bit[y]}
        earlier = {shift | delta: w & g for shift, w in earlier.items() for delta, g in other.items()}
    return {v: w for v, w in weights.items() if w}


def check_operator(r, W):
    n = 1+2*r
    X = [1 << (2*i+1) for i in range(r)]
    Y = [2*v for v in X]
    Q = 0
    for x, y in zip(X, Y):
        Q ^= mon(n)[x | y]
    target = Q ^ mon(n)[1]
    degrees = {}
    for v, w in W.items():
        dest = sum(((target >> (i ^ v)) & 1) << i for i in range(1 << n))
        assert not w & Q & ~dest
        degrees[v] = max(t.bit_count() for t in leading(anf(n, w)))
    assert max(degrees.values()) == r
    for u in range(1, 1 << r):
        key = sum(x for i, x in enumerate(X) if u >> i & 1)
        assert len({v & sum(Y) for v, d in degrees.items() if d == r and v & sum(X) == key}) >= 2
    assert moment(W, 0) == cube(n)
    for t in range(1, 1 << n):
        if t.bit_count() <= r:
            assert all(j.bit_count() < t.bit_count() for j in leading(anf(n, moment(W, t))))
    B = {}
    for t in range(1, 1 << r):
        a = sum(x for i, x in enumerate(X) if t >> i & 1)
        for i in leading(t):
            z = anf(n, moment(W, a | Y[i]))
            B[t, i] = (z >> ((a ^ X[i]) | 1)) & 1
    for t in range(1 << r):
        deg = sum(B[t | (1 << i), i] for i in range(r))
        assert deg % 2 == int(t in (0, (1 << r)-1))


def all_normals(n):
    # All hyperplanes of a nonsingular even-rank binary quadratic.
    U = range(1 << n)
    Q = [sum((v >> i & 3) == 3 for i in range(0, n, 2)) % 2 for v in U]
    R = [(2, sum((1 ^ Q[v]) << v for v in U))]
    ref = mon(n)[1]
    fail = loss(n, R, cube(n) ^ ref)
    assert any(fail)
    assert not any(loss(n, R, ref))

    def pair(x, y):
        return Q[x ^ y] ^ Q[x] ^ Q[y]

    def change(x, u):
        return x ^ (u if pair(x, u) ^ Q[u] ^ 1 else 0)

    for v in U[1:]:
        # Carry e_Z = 2 to v using the linear parts of at most two steps.
        path = [2, v] if v != 2 else [2]
        if v != 2 and not pair(2, v):
            path.insert(1, next(k for k in U if pair(2, k) and pair(k, v)))
        D = list(U)
        for a, b in zip(path, path[1:]):
            D = [change(x, a ^ b) for x in D]
        assert len(set(D)) == len(U) and all(Q[x] == Q[D[x]] for x in U)
        c = pair(v, D[0])
        assert all(pair(v, D[x]) == ((x & 1) ^ c) for x in U)
        target = sum((pair(v, x) ^ c) << x for x in U)
        assert not any(loss(n, R, target))
        assert loss(n, R, cube(n) ^ target) == fail
    print("normal and both signs", n, len(U)-1, "adverse defect", fail)


def growing():
    for r in range(1, 6):
        for flip in (0, 1):
            W = explicit(r, flip)
            assert len(W) == (3**(r+1)-1)//2
            check_operator(r, W)
        print("tail pairs", r, "both choices, shifts", len(W), "degree", r)
    # Grant the supplied elimination as a comparator only.
    for r in (2, 3):
        n = 2*r+1

        def trial(d):
            return translations(n+1, [source_quad(r+1)], 0, range(1 << n), degree=d)
        assert trial(r-1) is None
        data = trial(r)
        assert data
        check_operator(r, {v: poly(n, L) for v, L in data.items()})
        print("supplied elimination", r, len(data))


if __name__ == "__main__":
    six()
    adverse()
    missing_second()
    growing()
    for n in (4, 6, 8):
        all_normals(n)
    for bits in [(), (0,), (1,), *product((0, 1), repeat=2)]:
        linked(bits)
