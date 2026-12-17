"""Scaled high-label calculation for the zero-sum comparison.

The first input is the quadratic space on the scrambled root bits. The
second is the group parity table, as reduced univariate polynomials in
the field chart just recovered. It gives neither visits nor label order.
This checks the coefficient argument separately from the signed print.
"""

from collections import Counter
from functools import reduce
from itertools import combinations, combinations_with_replacement, product
from operator import xor
from random import Random

B = 24
N = 1 << B
D = 2 * B
L = 3
R = 2
PAIRS = list(combinations(range(B), 2))
AXES = range(L)
BANKS = range(3)
POINTS = range(8)
EXP = sorted([1 << i for i in range(B)] + [(3 << i) % (N - 1) for i in range(B)])
WINDOW = [[e for e in EXP if not e & ~(15 << (8 * j))] for j in BANKS]


def add(it):
    return reduce(xor, it, 0)


def bits(x):
    while x:
        i = (x & -x).bit_length() - 1
        yield i
        x &= x - 1


def ip(x, y):
    return (x & y).bit_count() & 1


def elim(rows):
    base = {}
    deps = []
    for i, x in enumerate(rows):
        a = 1 << i
        while x:
            j = x.bit_length() - 1
            if j not in base:
                base[j] = x, a
                break
            u, v = base[j]
            x ^= u
            a ^= v
        if not x:
            deps.append(a)
    return base, deps


def solution(base, x):
    result = 0
    while x:
        y, a = base[x.bit_length() - 1]
        x ^= y
        result ^= a
    return result


def binary_kernel(rows, width):
    base = elim(rows)[0]
    out = []
    for i in range(width):
        if i not in base:
            x = 1 << i
            for j in sorted(base):
                x |= ip(base[j][0], x) << j
            out.append(x)
    return out


class Field:
    def __init__(self, p):
        self.p = p
        assert p.bit_length() == B + 1
        x = 2
        for i in range(B):
            x = self.mul(x, x)
            if i + 1 in [B // 2, B // 3]:
                u, v = x ^ 2, p
                while u:
                    if u < v:
                        u, v = v, u
                    if v:
                        u ^= v << (u.bit_length() - v.bit_length())
                    else:
                        break
                assert (u | v) == 1
        assert x == 2

    def mul(self, x, y):
        a = 0
        while y:
            if y & 1:
                a ^= x
            y >>= 1
            x <<= 1
            if x >= N:
                x ^= self.p
        return a

    def inv(self, x):
        assert x
        a = 1
        for i in range(B):
            a = self.mul(a, a)
            if i + 1 < B:
                a = self.mul(a, x)
        assert self.mul(x, a) == 1
        return a

    def dot(self, u, v):
        return add(self.mul(x, y) for x, y in zip(u, v, strict=True))

    def mat(self, a, b):
        return [[self.dot(r, c) for c in transpose(b)] for r in a]

    def rref(self, rows, width):
        rows = [list(v) for v in rows]
        pivots = []
        n = len(rows[0])
        for j in range(width):
            p = len(pivots)
            t = next((i for i in range(p, len(rows)) if rows[i][j]), None)
            if t is None:
                continue
            pivots.append(j)
            a = self.inv(rows[t][j])
            rows[t], rows[p] = rows[p], [self.mul(a, x) for x in rows[t]]
            for i, r in enumerate(rows):
                if i != p and r[j]:
                    b = r[j]
                    rows[i] = [r[k] ^ self.mul(b, rows[p][k]) for k in range(n)]
        return rows, pivots

    def kernel(self, rows):
        n = len(rows[0])
        a, pivots = self.rref(rows, n)
        for j in range(n):
            if j not in pivots:
                x = [0] * n
                x[j] = 1
                for p, k in enumerate(pivots):
                    x[k] = a[p][j]
                yield x

    def inverse(self, a):
        n = len(a)
        b, pivots = self.rref(
            [list(u) + [int(i == j) for j in range(n)] for i, u in enumerate(a)], n
        )
        assert len(pivots) == n
        return [u[n:] for u in b]


def transpose(a):
    return [list(t) for t in zip(*a, strict=True)]


def poles(F, frame):
    squares = [F.mul(x, x) for x in frame]
    return [F.mul(squares[i], frame[j]) ^ F.mul(frame[i], squares[j]) for i, j in PAIRS]


def binary_rows(p):
    return [sum(((x >> i) & 1) << j for j, x in enumerate(p)) for i in range(B)]


def recover_chart(space):
    # On the public quadratic wedges, solve D W + W D^t in the same space.
    tests = []
    annihilator = binary_kernel(space, len(PAIRS))
    for s in space:
        rows = [0] * B
        for i, j in (PAIRS[t] for t in bits(s)):
            rows[i] |= 1 << j
            rows[j] |= 1 << i
        units = [(rows[j] << (B * i)) ^ (rows[i] << (B * j)) for i, j in PAIRS]
        for t in annihilator:
            tests.append(add(units[i] for i in bits(t)))
    algebra = binary_kernel(tests, B * B)
    assert len(algebra) == B

    def frame_trial(v):
        rows = [(v >> (B * i)) & (N - 1) for i in range(B)]
        x = 1
        table = []
        for _ in range(B):
            table.append(x)
            x = sum(ip(x, a) << i for i, a in enumerate(rows))
        base = elim(table)[0]
        if len(base) != B:
            return None
        F = Field(N | solution(base, x))
        eigen = [
            [((a >> j) & 1) ^ (2 if i == j else 0) for j in range(B)]
            for i, a in enumerate(rows)
        ]
        (col,) = F.kernel(eigen)
        assert len(elim(col)[0]) == B
        return F, col

    # Evaluation order is fixed by the binary basis of the recovered algebra.
    for mask in range(1, N):
        result = frame_trial(add(algebra[i] for i in bits(mask)))
        if result is not None:
            F, chart = result
            assert len(elim(space + binary_rows(poles(F, chart)))[0]) == B
            print("root algebra", len(algebra), "trial", mask, "field", hex(F.p))
            return F, chart
    raise ValueError("no generator")


def trace_frame(F):
    def trace(x):
        v = 0
        for _ in range(B):
            v ^= x
            x = F.mul(x, x)
        assert v in (0, 1)
        return v

    return elim(
        [sum(trace(F.mul(1 << i, 1 << j)) << j for j in range(B)) for i in range(B)]
    )[0]


def convert(F, frame, hidden):
    # This conversion is on the test generator's side. It supplies only
    # the anonymous group counts, with each polynomial fully expanded.
    trace = trace_frame(F)
    polar = elim(binary_rows(poles(F, frame)))[0]
    first = elim(binary_rows(frame))[0]
    cubes = [F.mul(x, F.mul(x, x)) for x in frame]

    def terms(triple):
        c, linear, quad = triple
        v = solution(polar, quad)
        w = solution(first, linear ^ sum(ip(v, x) << j for j, x in enumerate(cubes)))
        poly = {0: c}
        for e, u in [(1, solution(trace, w)), (3, solution(trace, v))]:
            for _ in range(B):
                poly[e] = u
                e = (e << 1) % (N - 1)
                u = F.mul(u, u)
        return {e: a for e, a in poly.items() if a}

    return [[terms(p) for p in label] for label in hidden]


def xor_poly(*polys):
    out = {}
    for p in polys:
        for e, v in p.items():
            out[e] = out.get(e, 0) ^ v
    return {e: v for e, v in out.items() if v}


def times(F, f, g):
    out = {}
    for a, x in f.items():
        for b, y in g.items():
            e = a + b
            if e >= N:
                e -= N - 1
            out[e] = out.get(e, 0) ^ F.mul(x, y)
    return {e: v for e, v in out.items() if v}


def group_polys(F, H):
    moments = []
    for a in POINTS:
        terms = [
            reduce(lambda s, t: times(F, s, t), (row[j] for j in bits(a)), {0: 1})
            for row in H
        ]
        moments.append(xor_poly(*terms))
    return [xor_poly(*(p for j, p in enumerate(moments) if j & i == i)) for i in POINTS]


def labels(group):
    span = [0, 255]
    generators = []
    for mask in range(1, 256):
        if mask in span:
            continue
        response = xor_poly(*(group[i] for i in bits(mask)))
        if not all(e == 0 or e in EXP for e in response):
            continue
        span += [m ^ mask for m in span]
        generators.append(mask)
    assert len(span) == 16 and len(generators) == L
    chart = [
        sum(((mask >> i) & 1) << j for j, mask in enumerate(generators)) for i in POINTS
    ]
    assert sorted(chart) == list(POINTS)
    return chart


def unique_positions():
    # Check the separation facts for this finite alphabet, counting
    # even the mixed terms involving a constant or a repeated exponent.
    E = [0] + EXP
    counts = [
        Counter(sum(c) % (N - 1) for c in combinations_with_replacement(E, r))
        for r in (2, 3)
    ]
    for a, b in combinations(BANKS, 2):
        assert all(
            counts[0][(i + j) % (N - 1)] == 1 for i, j in product(WINDOW[a], WINDOW[b])
        )
    assert all(counts[1][sum(ex) % (N - 1)] == 1 for ex in product(*WINDOW))
    distant = {}
    for i in EXP:
        distant[i] = [
            a
            for a in BANKS
            if i not in WINDOW[a]
            and all(counts[0][(i + j) % (N - 1)] == 1 for j in WINDOW[a])
        ]
    assert all(distant.values())
    print(
        "separated",
        [len(a) for a in WINDOW],
        "allowed anchors",
        Counter(map(len, distant.values())),
    )
    return distant


def recover(F, group):
    chart = labels(group)
    distant = unique_positions()
    columns = {
        a: xor_poly(*(g for x, g in zip(chart, group) if x & a == a)) for a in POINTS
    }
    triple = columns[7]
    pair = {(u, v): columns[(1 << u) | (1 << v)] for u in AXES for v in AXES if u != v}

    def pair_rows(a, b, u, v):
        return [[pair[u, v].get(i + j, 0) for j in WINDOW[b]] for i in WINDOW[a]]

    proj = {}
    for a, u in product(BANKS, AXES):
        b = (a + 1) % 3
        v, w = [i for i in AXES if i != u]
        candidates = list(F.kernel(transpose(pair_rows(a, b, v, w))))
        image = F.mat(candidates, pair_rows(a, b, u, v))
        _, good = F.rref(transpose(image), len(image))
        assert len(good) == R
        proj[a, u] = [candidates[i] for i in good]

    def Q(a, u, b, v):
        assert a != b and u != v
        return F.mat(F.mat(proj[a, u], pair_rows(a, b, u, v)), transpose(proj[b, v]))

    # Each projected first-coordinate slice is B diag(A_j) C^t.
    # Right-multiply by (BC^t)^(-1) and recover the column labels.
    factors = {}
    spectra = []
    for functional in proj[0, 0]:
        part = [
            [
                F.dot(functional, [triple.get(i + j + k, 0) for i in WINDOW[0]])
                for k in WINDOW[2]
            ]
            for j in WINDOW[1]
        ]
        sl = F.mat(F.mat(proj[1, 1], part), transpose(proj[2, 2]))
        spectra.append(F.mat(sl, F.inverse(Q(1, 1, 2, 2))))

    T = next(M for M in spectra if M[0][0] != M[1][1])
    # Solve the degree-two characteristic equation as a binary linear map.
    tr = T[0][0] ^ T[1][1]
    det = F.mul(T[0][0], T[1][1]) ^ F.mul(T[0][1], T[1][0])
    root = solution(elim([F.mul(1 << i, (1 << i) ^ tr) for i in range(B)])[0], det)
    eig = []
    for t in (root, root ^ tr):
        (vec,) = F.kernel(
            [
                [x ^ (t if i == j else 0) for j, x in enumerate(u)]
                for i, u in enumerate(T)
            ]
        )
        j = next(i for i, x in enumerate(vec) if x)
        eig.append([F.mul(F.dot(M[j], vec), F.inv(vec[j])) for M in spectra])
    factors[0, 0] = transpose(eig)
    while len(factors) < 9:
        before = len(factors)
        for a, u in product(BANKS, AXES):
            if (a, u) in factors:
                continue
            for (b, v), basis in list(factors.items()):
                if a != b and u != v:
                    factors[a, u] = F.mat(Q(a, u, b, v), F.inverse(transpose(basis)))
                    break
        assert before < len(factors)
    print("label chart", chart, "two distinct eigenvalues", root, root ^ tr)

    def undo(row, a, v):
        # row is a combination of the columns with visit label v.
        y = [F.dot(t, row) for t in proj[a, v]]
        return [F.dot(t, y) for t in F.inverse(factors[a, v])]

    H = [[{} for u in AXES] for _ in range(R)]
    for i in EXP:
        a = distant[i][0]
        for u in AXES:
            v = (u + 1) % 3
            y = undo([pair[u, v].get(i + j, 0) for j in WINDOW[a]], a, v)
            for h, x in zip(H, y):
                if x:
                    h[u][i] = x
    constants = []
    for u in AXES:
        v = (u + 1) % 3
        corrected = xor_poly(pair[u, v], *(times(F, h[u], h[v]) for h in H))
        assert all(not e or e in EXP for e in corrected)
        constants.append(undo([corrected.get(i, 0) for i in WINDOW[0]], 0, v))
    for h, bits_ in zip(H, transpose(constants)):
        for p, x in zip(h, bits_):
            assert x in (0, 1)
            if x:
                p[0] = x
    out = group_polys(F, H)
    assert all(out[i] == g for i, g in zip(chart, group))
    return H, chart


def check():
    rng = Random(44)
    F0 = Field(N + 27)
    while len(elim(frame := [rng.randrange(N) for _ in range(B)])[0]) < B:
        pass
    wedge = binary_rows(poles(F0, frame))
    hidden = [
        [
            (
                rng.randrange(2),
                rng.randrange(N),
                add(wedge[i] for i in bits(rng.randrange(N))),
            )
            for _ in AXES
        ]
        for _ in range(R)
    ]
    order = list(POINTS)
    rng.shuffle(order)
    # The first call sees only the binary quadratic subspace.
    F, view = recover_chart(wedge)
    original = convert(F, view, hidden)
    grouped = group_polys(F, original)
    scrubbed = [grouped[i] for i in order]
    # The second call sees only anonymous group polynomials in this chart.
    rebuilt, chart = recover(F, scrubbed)
    # After recovery compare every polynomial, including the unknown constants.
    change = [chart[order.index(i)] for i in POINTS]
    assert all(
        change[a ^ b] == change[a] ^ change[b] ^ change[0]
        for a, b in product(POINTS, repeat=2)
    )
    rebased = []
    for row in original:
        rotated = []
        for v in AXES:
            q = {0: 1} if change[0] >> v & 1 else {}
            rotated.append(
                xor_poly(
                    q,
                    *(
                        p
                        for i, p in enumerate(row)
                        if ((change[1 << i] ^ change[0]) >> v) & 1
                    ),
                )
            )
        rebased.append(rotated)
    assert rebuilt == rebased or rebuilt == rebased[::-1]
    print(
        "all visit bits",
        R * L,
        "field coefficients",
        R * L * (D + 1),
        "reversed",
        rebuilt != rebased,
        "change",
        change,
    )


if __name__ == "__main__":
    check()
