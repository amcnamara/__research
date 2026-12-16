"""The sign probe family with every physical site flexible.

Only two-rail sign addresses are measured symbolically. Full decoded
target words and all their history entries are checked directly.
"""

from collections import Counter
from itertools import pairwise
from math import isqrt
from random import Random

from checking_each_bit_used_to_keep_one_pair_answer import (
    classes,
    location,
    oracle,
    separated,
    shape,
)
from choosing_a_pair_without_finding_a_propagation_witness import parity
from choosing_one_pair_on_a_fixed_matching_of_positive_triples import (
    avoid,
    clause,
    holds,
    matching,
)
from forcing_every_full_pair_to_read_distant_signs import design, example, support
from keeping_the_same_signed_matching_through_the_last_pair_reply import Setup
from reading_a_signed_matching_without_any_fixed_site import read
from reading_enough_signs_for_one_safe_prohibition import read as old


def make(G, r):
    n = len(G.A)
    q = len(G.forms) - 1
    taps = [w for w, *_ in G.markers]
    marked = set(taps)
    keys = (
        list(range(1, 3 * n + 1))
        + taps
        + [x for x in range(3 * n + 1, q + 1) if x not in marked]
    )
    assert len(keys) == q
    body = [(-j, j, j) for j in range(1, 3 * n + 1)]
    for gate in G.gates:
        body.extend(parity(gate, 0))
    marks = []
    for w, u, v, a, b, t in G.markers:
        z = (r >> t & 1) ^ a ^ b
        marks.append(6 * q + 3 * len(body) + 6)
        body.extend(
            [
                (1, -1, w),
                (u * (1 - 2 * a), v * (1 - 2 * b), w * (2 * z - 1)),
                (1, -1, w),
            ]
        )
    low = 6 * q + 3 * len(body)
    H = 4608 * (1 + isqrt((low - 1) // 4608)) ** 2
    body.extend((1, -1, 1) for _ in range((H - low) // 3))
    paths = {i: [] for i in keys}
    s = 6 * q
    for row in body:
        for x in row:
            s += 1
            paths[abs(x)].append(s if x > 0 else -s)
    assert s == H
    J = []
    for k, x in enumerate(keys):
        P = paths[x]
        if x in marked:
            assert len(P) == 7
            P[2:] = P[4:] + P[2:4]
        a = 6 * k + 1
        paths[x] = [a, a + 3, a + 4, *P, -a - 1, -a - 2, -a - 5]
        J.extend(avoid(u, -v) for u, v in pairwise(paths[x]))
    assert len(J) == H - q
    return Setup(H, q, tuple(J), paths, {}, tuple(marks))


def inspect(S, T, n):
    H = S.H
    params = shape(H)
    assert H == T.H and len(S.J) == len(T.J)
    assert all(e[:2] == f[:2] for e, f in zip(S.J, T.J, strict=True))
    assert Counter(-x for b in T.J for x in clause(*b) if x < 0) == Counter(
        range(1, H + 1)
    )
    start = sum(len(S.paths[i]) - 1 for i in range(1, 3 * n + 1))
    stop = start + 12 * len(S.switched)
    assert S.J[:start] == T.J[:start] and S.J[stop:] == T.J[stop:]
    for k in range(start, stop, 96):
        a, b = S.J[k : k + 96], T.J[k : k + 96]
        assert sum(location(H, *params, q) for q in a) == sum(
            location(H, *params, q) for q in b
        )
        assert sum(u != v for u, v in zip(a, b, strict=True)) in (0, 16)
    return start


def grouped(S, G):
    m = {}
    for w, *_ in G.markers:
        P = S.paths[w]
        assert len(P) == 13
        assert min(map(abs, P[3:-3])) == -P[3]
        assert P[5] == abs(P[6]) - 3 and P[7] == abs(P[6]) + 3
        m.update({abs(x): w for x in P})
    assert all(len({m[v] for v in R if v in m}) <= 1 for R in matching(S.H))
    return len(m)


def check(n, attempts):
    A, B, d = example(n, attempts)
    G = design(A)
    S = make(G, 0)
    P = classes(G, B)
    k, i, j = separated(P, d)
    query = P[i] ^ P.get(j, 0)
    assert k == query.bit_count()
    E = (S.H**2 - sum(len(p) ** 2 for p in S.paths.values())) // 2
    print("size", n, S.H, S.n, len(S.J), E, grouped(S, G), d, k, flush=True)
    for R in (0, (1 << (3 * n)) - 1, Random(2451).getrandbits(3 * n)):
        T = make(G, R) if R else S
        start = inspect(S, T, n)
        fixed = oracle(A, B, G, R)
        y = T.inject(fixed)
        assert holds(y, matching(S.H)) and holds(y, [clause(*u) for u in T.J])
        L = set(T.switched)
        for w, W in T.paths.items():
            for x in W:
                if abs(x) not in L:
                    assert y[abs(x) - 1] == ((P[w] & R).bit_count() & 1) ^ int(x < 0)
        for w, u, v, a, b, r in G.markers:
            assert y[abs(T.paths[w][6]) - 1] == 1 ^ a ^ b ^ (
                (P[-w] & R).bit_count() & 1
            )
        bit = 0
        for r in support(query):
            q = start + 96 * r + 5
            bit ^= T.J[q][-1] ^ S.J[q][-1]
        assert bit == ((query & R).bit_count() & 1)
        ob = []
        reply = read(T.H, T.J, width=4, log=ob)
        assert reply and holds(y, [clause(*reply)])
        assert old(T.H, T.J, width=4) is None
        print("signs", n, ob, reply, y[0], y[6], flush=True)


if __name__ == "__main__":
    check(63, 128)
    check(131, 12)
