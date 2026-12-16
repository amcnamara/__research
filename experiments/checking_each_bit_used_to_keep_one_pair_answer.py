"""Compare the actual signed matching histories with all formal
linear labels and the arithmetic used to encode a variable length name."""

from collections import Counter
from itertools import combinations, product
from math import isqrt
from random import Random

from choosing_one_pair_on_a_fixed_matching_of_positive_triples import (
    clause,
    holds,
    matching,
)
from forcing_every_full_pair_to_read_distant_signs import (
    TRIGGERS,
    act,
    build,
    design,
    example,
    support,
)
from reading_enough_signs_for_one_safe_prohibition import read


def shape(H):
    # All dimensions are for the unpermuted SafeFind.Raw.inventory.
    a = isqrt(H // 2)
    assert a % 16 == 0 and 2 * a * a == H
    r = (9 * H + 1).bit_length()
    l = (a // 16).bit_length()
    first = 5 * H + r * 9 * a * a + 1
    adder = 9 * (r + 4) + 2 * (r + 1)
    window = 5 * adder + 2 * (r - 4) + 8
    N = first + 6 * H + H * window
    rows = 2 * H + 1 + 20 * H + (3 * window + 2 * adder + 1) * H + H + 2 * (H - 2 * l)
    m = rows + 2 * N
    k = 1 + 6 * m * ((18 * 2 * N + 9 + 6 * m - 1) // (6 * m))
    return k, N, rows


def location(H, k, N, rows, b):
    i, j, s, t = b
    x, y = 2 * (H + i), 2 * (H + j)
    r, c = (x, y) if s == t else (y, N + x)
    return 324 * k * (rows + r) + 108 * (k + 5 + 18 * c + 8) + 9 + 3 * ((3 - 2 * t) % 3)


def address(S, T):
    """Compare all signs, including the unchanged fields in each group."""
    H = S.H
    k, N, rows = shape(H)
    assert T.H == H and len(S.J) == len(T.J)
    m = len(S.switched)
    start = 2 * len(S.fixed) + sum(len(S.paths[i]) - 1 for i in range(1, 3 * S.n + 1))
    stop = start + 8 * m
    assert S.J[:start] == T.J[:start] and S.J[stop:] == T.J[stop:]
    for i in range(start, stop, 64):
        B = S.J[i : i + 64]
        C = T.J[i : i + 64]
        assert [b[:2] for b in B] == [b[:2] for b in C]
        assert sum(location(H, k, N, rows, b) for b in B) == sum(
            location(H, k, N, rows, c) for c in C
        )
        assert sum(b != c for b, c in zip(B, C, strict=True)) in (0, 16)
        assert Counter(u for b in B for u in clause(*b)) == Counter(
            u for c in C for u in clause(*c)
        )
        for j in range(0, 64, 8):
            x, y = B[j + 3 : j + 5]
            g, h = C[j + 3 : j + 5]
            diff = (
                location(H, k, N, rows, x)
                + location(H, k, N, rows, y)
                - location(H, k, N, rows, g)
                - location(H, k, N, rows, h)
            )
            assert abs(diff) == (x != g) * (12 * 324 * k + 1944 * (2 * N - 12) - 3)
    return m // 8


def oracle(A, inv, D, source):
    """Verify true primary and auxiliary readings independently of the reader."""
    n = len(A)
    mask = (1 << n) - 1
    x = 0
    for i in range(3):
        chunk = (source >> (n * i)) & mask
        solution = sum(((b & chunk).bit_count() % 2) << j for j, b in enumerate(inv))
        assert (
            sum(((a & solution).bit_count() % 2) << j for j, a in enumerate(A)) == chunk
        )
        x |= solution << (n * i)
    return [(e & x).bit_count() % 2 for e in D.forms[1:]]


def classes(D, inv):
    """Group actual coordinate readings by linear part, with same-path
    pairs of labels marked ineligible, and compute the minimum XOR weight.
    """
    n = len(inv)
    direct = [b << (i * n) for i in range(3) for b in inv]
    M = {i: act(direct, f) for i, f in enumerate(D.forms) if i}
    P = M.copy()
    for w, u, v, _, _, t in D.markers:
        val = M[w] ^ (1 << t)
        assert val == M[u] ^ M[v]
        P[-w] = val
    assert len(set(P.values())) == len(P)
    return P


def separated(P, limit):
    # Pair census on the signed readings after identification by path
    # and sign type. Check every eligible pair, not just a chosen response.
    blocks = list(P.items())
    mid = min(P, key=lambda i: P[i].bit_count())
    plan = (P[mid].bit_count(), mid, 0)
    for i, (a, u) in enumerate(blocks):
        take, b = min(
            (((u ^ v).bit_count(), b) for b, v in blocks[:i] if b != -a),
            default=(plan[0] + 1, 0),
        )
        plan = min(plan, (take, a, b))
    assert plan[0] >= limit
    return plan


def direct(S, P, T, plan):
    # Paid reads are at explicit offsets in T.J. Everything else, including
    # the baseline signs S.J for the zero vector, comes from the fixed template.
    k, a, b = plan

    def sample(i):
        v = S.paths[abs(i)]
        x = v[0] if i > 0 else v[len(v) // 2]
        return abs(x) - 1, int(x < 0)

    i, u = sample(a)
    other = b if b else (1 if abs(a) != 1 else 2)
    j, v = sample(other)
    test = P[a] ^ P.get(b, 0)
    assert test.bit_count() == k
    at = 2 * len(S.fixed) + sum(len(S.paths[t]) - 1 for t in range(1, 3 * S.n + 1))
    bit = 0
    for s in support(test):
        q = at + 64 * s + 3
        bit ^= T.J[q][-1] ^ S.J[q][-1]
    # Forbid the opposite single bit, or the opposite XOR.
    first, second = bit ^ u ^ 1, v if b else 0
    return (i, j, first, second) if i < j else (j, i, second, first)


def assess(S, D, V, source, P, choice):
    trace = []
    y, b = read(S.H, S.J, width=20, log=trace)
    assert y == S.inject(V) and holds(y, matching(S.H)) and holds(y, [clause(*b)])
    if choice:
        assert holds(y, [clause(*choice)])
    assert trace == [(3 * len(D.A), len(D.gates), 3 * len(D.A), len(D.markers))]
    marker = set(S.switched)
    active = 0
    square = 0
    flags = {}
    for i, R in S.paths.items():
        active += len(R)
        square += len(R) ** 2
        code = R[len(R) // 2]
        if -i in P:
            assert (
                abs(code) in marker
                and len(R) == 9
                and R[3] == abs(code) - 3
                and R[5] == abs(code) + 3
            )
            flags[abs(code)] = i
        for v in R:
            if abs(v) not in marker:
                assert y[abs(v) - 1] == (((P[i] & source).bit_count() & 1) ^ int(v < 0))
    for m, (w, _, _, a, c, _) in zip(S.switched, D.markers, strict=True):
        assert flags[m] == w
        assert y[m - 1] == (1 ^ a ^ c ^ ((P[-w] & source).bit_count() & 1))
    return (active**2 - square) // 2, b


def feeds(P, controlled):
    """Each arithmetic toll is affected by at most one dial.
    All ordinary site-test gates and inputs are independent of the target."""
    H = P.H
    sites = {abs(v): i for i in controlled for v in P.paths[i]}
    assert all(len({sites[v] for v in row if v in sites}) <= 1 for row in matching(H))
    return len(sites)


def census(n, attempts):
    A, D, d = example(n, attempts)
    assert all(act(A, v) == 1 << i for i, v in enumerate(D))
    G = design(A)
    P = classes(G, D)
    plan = separated(P, d)
    low = plan[0]
    S = build(G, 0)
    controlled = {w for w, *_ in G.markers}
    count = feeds(S, controlled)
    assert len({S.paths[i][1] for i in range(1, 3 * n + 1)}) == 3 * n
    seq = sorted(S.paths, key=lambda j: S.paths[j][0])
    for i in seq[: 3 * n] + seq[-3 * n :]:
        assert i not in controlled
        v = S.paths[i][1]
        assert v < 0 and all(abs(t) > -v for t in S.paths[i] if t != v)
    assert all(abs(S.paths[i][1]) <= 9 * n for i in seq[: 3 * n])
    F = []
    for r in (0, (1 << (3 * n)) - 1, Random(2451).getrandbits(3 * n)):
        T = build(G, r)
        assert address(S, T) == 3 * n
        fast = direct(S, P, T, plan)
        E, b = assess(T, G, oracle(A, D, G, r), r, P, fast)
        F.append((b, fast))
    print(
        "initial",
        n,
        3 * n,
        d,
        low,
        S.H,
        len(S.J),
        len(G.forms) - 1,
        len(P),
        count,
        E,
        F,
        flush=True,
    )
    return A, G, S


def tiny(W, pins, b, frontier):
    """Two actual list orders on selected paths. Lengths, signs, positions
    and the chronological pair names are unchanged. Other paths omitted."""
    paths = list(W.values())
    links = sorted(
        (abs(x), i, r, int(x < 0)) for i, P in enumerate(paths) for r, x in enumerate(P)
    )
    pools = [(1 << (len(p) + 1)) - 1 for p in paths]
    allowed = []
    for x, i, r, s in links:
        ones = ((1 << (r + 1)) - 1) ^ (pools[i] if s else 0)
        if x in pins:
            pools[i] &= ones if pins[x] else ~ones
        allowed.append((i, ones))
    out = [(0, pools)]
    for j, (i, mask) in enumerate(allowed):
        nxt = []

        def try_bit(w, M, u, j=j, i=i, mask=mask, nxt=nxt):
            a = M[i] & (mask if u else ~mask)
            if a:
                N = M.copy()
                N[i] = a
                nxt.append((w | u << j, N))

        if frontier:
            for u in range(2):
                for w, M in out:
                    try_bit(w, M, u)
        else:
            for w, M in out:
                for u in range(2):
                    try_bit(w, M, u)
        out = nxt[:b]
    assert len(out) == b
    return [w for w, _ in out], [i for _, i, _, _ in links]


def bank(G, S):
    """Cross three right sides, all eight sign choices, both list orders,
    all settings on a pinned pair. Include unequal signs and pinned markers."""
    n = S.n
    paths = sorted(S.paths, key=lambda j: S.paths[j][0])
    first = paths[:5]
    last = paths[-5:]
    middle = [G.markers[8 * j][0] for j in range(3)]
    draws = first + middle + last
    families = []
    for r in range(8):
        P = {i: S.paths[i].copy() for i in draws}
        for h, i in enumerate(middle):
            if r >> h & 1:
                P[i][4] *= -1
        families.append(P)
    checked = 0
    for f in range(2):
        for a, b in combinations((first[0], *middle, last[-1]), 2):
            for u, v in product(range(2), repeat=2):
                pins = {
                    abs(S.paths[a][4 if a in middle else 0]): u,
                    abs(S.paths[b][4 if b in middle else 0]): v,
                }
                W = []
                for P in families:
                    data, ids = tiny(P, pins, 8, f)
                    W.append(data)
                for j in range(3):
                    same = sum(
                        1 << k for k, i in enumerate(ids) if draws[i] != middle[j]
                    )
                    for r in range(8):
                        assert all(
                            ((x ^ y) & same) == 0
                            for x, y in zip(W[r], W[r ^ (1 << j)], strict=True)
                        )
                    checked += 1
    print("restricted paths", n, checked, flush=True)


def patterns():
    counts = []
    for z in product((0, 1), repeat=5):
        t = sum(z[i] == a and z[j] == b for i, j, a, b in TRIGGERS)
        assert t
        counts.append(t)
    print("trigger count", sorted(Counter(counts).items()))


if __name__ == "__main__":
    patterns()
    _, G, S = census(63, 128)
    bank(G, S)
    del G, S
    census(131, 12)
