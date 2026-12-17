"""Adaptive sign splitting on one seven-clause determinant.

The two final contexts are searched explicitly. No claim of a fast
search over general suffixes. The public dictionary is the one used
for the measured parity in testing_a_signed_determinant_at_the_true_address.
"""

import gc
from collections import Counter
from fractions import Fraction as F
from functools import partial, reduce
from itertools import permutations, product
from operator import xor
from random import Random

from testing_a_signed_determinant_at_the_true_address import (
    PAD,
    SIZE,
    bit,
    circuit,
    cut,
    force,
    make_source,
    packed,
    parity,
    quotient,
    read,
    relabel,
    rename,
    rows,
    satisfied,
    ternary,
)


def mixed_cycle_counts():
    # Codes for the 7 forbidden triples on the way to solution 000.
    # Clause order first name to second to last. At a missing first
    # site the second pair needs a failing last literal. At a missing
    # second site both values of that literal work.
    n = 7
    all_ = (1 << n) - 1
    x, y, z = (sum(((i + 1) >> j & 1) << i for i in range(n)) for j in range(3))
    maps = []
    for perm in permutations(range(1, n)):
        p = (0,) + perm
        flow = {}
        for b in range(1, all_):
            r = sum((b >> i & 1) << j for i, j in zip(p, p[1:] + p[:1]))
            assert (r & ~b, b & ~r) not in flow
            flow[r & ~b, b & ~r] = b
        maps.append(flow)
    # Each transition pair forces the masks, so tally simultaneously
    # over the second cycle with a dictionary of bitsets of permutations.
    table = {}
    for j, flow in enumerate(maps):
        for k, b in flow.items():
            row = table.setdefault(k, {})
            row[b] = row.get(b, 0) | (1 << j)
    freq = Counter()
    for i, flow in enumerate(maps):
        counts = [0] * len(maps)
        for (t, s), a in flow.items():
            for b, positions in table[s, t].items():
                miss = all_ & ~(s | t | (x ^ a) | (y ^ b))
                val = int(not (s & z or miss & ~z)) + int(not (s & ~z or miss & z))
                if val:
                    while positions:
                        bit = positions & -positions
                        counts[bit.bit_length() - 1] += val
                        positions -= bit
        freq.update(counts)
    assert (sum(freq.values()), min(freq), max(freq), freq[9]) == (720**2, 9, 65, 48)
    print(
        "ordered name cycles",
        sum(freq.values()),
        "mixed costs",
        min(freq),
        max(freq),
        "at minimum",
        freq[9],
        flush=True,
    )


def ident(n):
    return [[F(i == j) for j in range(n)] for i in range(n)]


def scaled(s, r):
    return [s * x for x in r]


def sub(x, s, y):
    return [a - s * b for a, b in zip(x, y)]


def eliminate(M):
    E = {}
    sign = F(1)
    for i, r in enumerate(M):
        r = list(map(F, r))
        for j, y in E.items():
            if r[j]:
                r = sub(r, r[j], y)
        j = next((j for j, v in enumerate(r) if v), None)
        if j is None:
            return E, F(0)
        sign *= r[j] * (-1) ** sum(k > j for k in E)
        E[j] = scaled(1 / r[j], r)
    return E, sign


def det(M):
    assert all(len(row) == len(M) for row in M)
    return eliminate(M)[1]


def nulls(M):
    # Return left relations by appending the identity.
    n = len(M)
    E, _ = eliminate([list(x) + y for x, y in zip(M, ident(n))])
    return [x[n:] for i, x in E.items() if i >= n]


def extend(n, initial):
    E, _ = eliminate(initial)
    V = initial[:]
    assert len(E) == len(initial)
    for i, x in enumerate(ident(n)):
        if i not in E:
            V.append(x)
    V[-1] = scaled(1 / det(V), V[-1])
    assert det(V) == 1
    return V


def product_rows(T, M):
    return [[sum(a * b for a, b in zip(row, col)) for col in zip(*M)] for row in T]


def projected(fixed, alternatives):
    E, d = eliminate(fixed)
    if not d:
        return None
    n = len(fixed[0])
    out = []
    for x in alternatives:
        r = list(map(F, x))
        for j, y in E.items():
            if r[j]:
                r = sub(r, r[j], y)
        out.append([r[i] for i in range(n) if i not in E])
    return out


def combine(A, B, s):
    return [sub(a, (1 if s >> i & 1 else -1), b) for i, (a, b) in enumerate(zip(A, B))]


def matrices(H):
    M = rows(H)
    for i in range(3):
        assert all(abs(c[i]) == i + 1 for c in H)
    return [[list(v[i::3]) for v in zip(*M)] for i in range(3)]


def suppress(V, i, epsilon):
    n = len(V)
    for j in range(n):
        V[j] = scaled(epsilon if j != i else epsilon ** (1 - n), V[j])
    assert det(V) == 1


def last_direction(prefix, A, B):
    # With A nonsingular modulo prefix, and B singular, make every
    # mixed minor zero by arranging the B images strictly below A.
    n = len(A)
    B0 = projected(prefix, B)
    assert B0 is not None
    W = extend(n, nulls(B0))
    J = len(nulls(B0))
    assert J > 0
    BH = product_rows(W, B)
    # Express the independent last n-J rows modulo prefix in basis A.
    C = projected(prefix, A)
    I = ident(n)
    E, _ = eliminate([u + v for u, v in zip(C, I)])
    assert len(E) == n
    L = []
    for r in product_rows(W, B0)[J:]:
        x = r + [F(0)] * n
        for j, y in E.items():
            if x[j]:
                x = sub(x, x[j], y)
        assert not any(x[:n])
        L.append(scaled(-1, x[n:]))
    V = extend(n, L)
    AH = product_rows(V, A)
    assert BH[J:] == [] or projected(prefix, BH[J:]) == projected(prefix, AH)[: n - J]
    return AH, BH


def adapt(H, signs, *, check=False):
    n = 7
    X, Y, Z = matrices(H)
    T = combine(*X, signs[0])
    # Fixed grouping of the 21 rows is odd.
    D = {(j, k): -det(T + Y[j] + Z[k]) for j, k in product(range(2), repeat=2)}
    ((j, k),) = [pair for pair, d in D.items() if d]
    assert abs(D[j, k]) == 1
    targets = [projected(T + Z[k], rows_) for rows_ in Y]
    wrong = [projected(T + Z[1 - k], rows_) for rows_ in Y]
    # All four contexts have independent exterior rows in this check.
    # An already deficient exterior needs no marked row.
    f, g = [(nulls(M)[0] if M is not None else ident(n)[0]) for M in wrong]
    null = nulls(targets[1 - j])[0]
    marker = (f, g)[1 - j]
    same = len(eliminate([marker, null])[0]) < 2
    A = extend(n, [(f, g)[j]])
    B = extend(n, [marker] if same else [marker, null])
    # Shrink all rows other than one left kernel row in the losing block.
    # Choose epsilon using a crude uniform Hadamard bound per draw.
    a = product_rows(A, Y[j])
    b = product_rows(B, Y[1 - j])
    bound = 1
    for u, v in zip(a, b):
        bound *= max(1, sum(map(abs, u)), sum(map(abs, v)))
    bound *= 2**n * 4 ** (2 * n)
    eps = F(1, 4) / bound
    suppress(B, int(not same), eps)
    b = product_rows(B, Y[1 - j])
    if wrong[0] is not None:
        for row in (a[0], b[0]):
            assert not any(projected(T + Z[1 - k], [row])[0])
    assert not any(projected(T + Z[k], [b[int(not same)]])[0])
    pair = (a, b) if j == 0 else (b, a)
    U = combine(*pair, signs[1])
    d = -det(T + U + Z[k])
    assert abs(d - D[j, k] * (-1) ** (j * parity(signs[1]))) <= F(1, 4)
    assert not det(T + U + Z[1 - k])
    c, e = last_direction(T + U, Z[k], Z[1 - k])
    pair = (c, e) if k == 0 else (e, c)
    answer = -det(T + U + combine(*pair, signs[2]))
    assert answer == d * (-1) ** (k * parity(signs[2]))
    if check:
        for i in range(1 << n):
            assert -det(T + U + combine(*pair, i)) == d * (-1) ** (k * parity(i))
    return answer


def trial():
    H = force((1, 2, 3), 1)
    rng = Random(278)
    hits = Counter()
    for i in range(128):
        S = (i, rng.randrange(128), rng.randrange(128))
        D = adapt(H, S, check=not i)
        target = (-1) ** parity(i)
        assert abs(D - target) <= F(1, 4)
        hits[D == target] += 1
    print("first masks", sum(hits.values()), "exact hits", hits[True], flush=True)


def source(old, *, flip=0):
    rng = Random(504)
    base = reduce(xor, (rng.randrange(32) for _ in range(5)))
    C, truth, val, m = make_source(old=old, first_row_delta=base ^ 4 ^ flip)
    for i in range(36, 39):
        for row in ternary((i if bit(truth, i) else -i,), PAD):
            C.remove(row)
    H = force((1, 2, 3), old)
    C.extend(tuple(a + 35 if a > 0 else a - 35 for a in row) for row in H)
    assert all(
        len(set(map(abs, row))) == 3 and any(bit(truth, a) for a in row) for row in C
    )
    assert bit(truth, 74) == (parity(old & 2) ^ flip)
    return C, truth, val, m


def recover(cols, clauses, *, extra=None):
    # The finite control makes the chosen layout dictionary public.
    sites = (1, 2, *range(36, 70))
    back = {abs(cols[i]): (i if cols[i] > 0 else -i) for i in sites}
    C = set()
    for a, b, c in clauses:
        if abs(a) in back and abs(b) in back and abs(c) in back:
            C.add(frozenset(back[t] if t > 0 else -back[-t] for t in (a, b, c)))
    H = []
    for row in C:
        if all(36 <= abs(t) < 39 for t in row):
            values = {abs(t) - 35: t - 35 if t > 0 else t + 35 for t in row}
            H.append(tuple(values[i] for i in (1, 2, 3)))
    H.sort()
    assert len(H) == 7
    q = 0
    for root in range(45, 70, 5):
        hit = [
            v
            for v in (1, -1)
            if all(frozenset(c) in C for c in ternary((root * v,), PAD))
        ]
        assert len(hit) == 1
        q ^= int(hit[0] == 1)
        for j in range(4):
            x = root + j
            if frozenset((x, 36 + j, -(x + 1))) in C:
                q ^= 2 << j
            else:
                assert all(frozenset(c) in C for c in ternary((x, -(x + 1)), PAD))
    assert q == 4
    d = [] if extra is None else [extra(H, q >> 1)]
    rng = Random(846)
    for _ in range(3):
        s = []
        for i in range(3):
            r = rng.randrange(64)
            s.append(r | ((parity(r) ^ (q >> (1 + i) & 1)) << 6))
        d.append(adapt(H, s))
    return d


def signed(old, *, extra=None):
    case = partial(source, old)
    printer, actual = circuit(400, source=case)
    n, C = printer.full()
    cols, clauses = rename(n, C, Random(847))
    del C
    model = read(n, clauses, power=4)
    cells, images = quotient(model, 256)
    assert n == SIZE and not model.unsafe and len(images) == 8
    assert tuple(g.bit_length() for g in cells) == model.loops
    assert all(g.bit_count() == 1 for g in cells)
    assert all(g.bit_count() == 4 for g in images)
    D = recover(cols, clauses, extra=extra)
    site = cols[74]
    a, b = (relabel(w, cols) for w in printer.pair(actual))
    assert satisfied(clauses, a, b)
    _, other, _, _ = case(flip=1)
    u, v = (relabel(w, cols) for w in printer.pair(other))
    assert packed(a ^ b, model.loops) != packed(u ^ v, model.loops)
    gains = []
    for d in D:
        real = cut(a, b, model.loops, images, site, d)
        fake = (real + cut(u, v, model.loops, images, site, d)) / 2
        assert fake == F(1, 2)
        gains.append(real - fake)
    assert gains == [F(1, 32)] * (3 + (extra is not None))

    print(
        "signed",
        old,
        n,
        len(clauses),
        site,
        [(-1 if d < 0 else 1) for d in D],
        "matched",
        fake,
        "gains",
        gains,
        flush=True,
    )


if __name__ == "__main__":
    mixed_cycle_counts()
    trial()
    for old in (1, 2):
        gc.disable()
        try:
            signed(old)
        finally:
            gc.enable()
            gc.collect()
