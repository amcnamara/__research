"""Finite compact directions, original rare signs and the loop obstruction."""

from collections import Counter
from itertools import combinations

import finding_a_cover_by_one_ternary_equation_per_square as f
from checking_two_adjacent_pairs_at_a_missing_centre import (
    Field,
    Random,
    Selector,
    affine,
    calls,
    controls,
    crossed,
    force,
    graph,
    packet,
    ports,
    printed_rows,
    probe,
    score,
    transformed,
)
from choosing_a_colour_inside_one_affine_ternary_square import (
    active,
    contours,
    opposite,
)
from choosing_a_colour_inside_one_affine_ternary_square import read as choose
from choosing_the_cheaper_anchor_on_one_internal_ternary_option import base, run
from reading_a_ternary_arc_without_a_common_centre import legal
from realizing_ternary_measurements_through_dense_offsets import (
    homogeneous,
)
from realizing_ternary_measurements_through_dense_offsets import read as dense


def ends(k, p):
    z, c = homogeneous(k, p)

    def mobile(v):
        return len(set(v)) > 1 or ((k - 1) * v[0] - c) % 3 != 0

    return mobile(z[:k]), mobile(z[-k:])


def compact():
    rows = 0
    for k in range(2, 19):
        for w, p in active(k):
            l, r = ends(k, p)
            assert l or r
            assert k == 2 or (l and r), (w, k, l, r)
            m = len(w)
            R = {}
            for i, q in enumerate(opposite(p)):
                s = 1 if q == "F" else -1
                f.add(
                    R,
                    f.total(
                        f.L(i + 1),
                        *(
                            f.L(i + 1 + s * j, -1)
                            for j in range(1, k + 1)
                            if 0 <= i + j * s < m
                        ),
                    ),
                )
            assert len(R) == m - 1
            line = [0] * k + list(map(int, w)) + [0] * k
            for i, c in enumerate(opposite(p), k):
                window = line[i + 1 : i + k + 1] if c == "F" else line[i - k : i]
                assert sum(window) % 3 == line[i]
            rows += 1
    print("blocks", rows)
    for k in (2, 3, 4, 5, 9, 14):
        for side in (0, 1):
            n = max(50, 14 * k + 3)
            arcs = [(1, [i for i in range(a, a + k + 1)]) for a in range(-k, 1)] + [
                (-1, [i for i in range(a, a + k)]) for a in range(-k, 2)
            ]
            probes = [
                (a, b)
                for a, b in combinations(range(len(arcs)), 2)
                if not {a, b} <= {0, k, k + 1, 2 * k + 2}
            ]
            forms = [[(1, [i])] for i in range(-k, k + 1) if i] + [
                [arcs[a], arcs[b]] for a, b in probes
            ]
            hit = set()
            for w, p in active(k):
                if not ends(k, p)[side]:
                    continue
                for a in range(-k - len(w) + 1, k + 1):
                    z = [0] * n
                    for i, x in enumerate(w):
                        z[a + i] = int(x)
                    if sum(z[1 : k + 1]) % 3 != z[0] or sum(z[-k:]) % 3 != z[0]:
                        continue
                    for j, F in enumerate(forms):
                        if (sum(v * sum(z[i] for i in ids) for v, ids in F) - z[0]) % 3:
                            hit.add(j)
            assert len(hit) == len(forms), (
                k,
                side,
                [t for j, t in enumerate(forms) if j not in hit],
            )
            print("detected", k, side, len(hit))


def random_probes():
    rng = Random(1776)
    cases = Counter()
    for k in (2, 3, 4, 5, 8, 13):
        n = max(50, 14 * k + 3)
        P = ports(graph(n, k + 1))
        for j in range(70):
            # Choose both anchors in the difficult part of the order.
            g, h = rng.sample([i % (2 * n) for i in range(-2 * k - 2, 2)], 2)
            d = {i: rng.randrange(3) for i in range(2 * n)}
            d[0] = (d[0] - sum(d.values())) % 3
            log = []
            line = list(contours(P, d, P[0], g, h, log))
            assert all(legal(P, d, X) for X in line)
            if {g, h} <= set(P[0]):
                assert len(line) == 6
                continue
            assert len(line) == 3, (k, j, g, h, log[:1])
            row = P[0]
            diff = [(line[1][i] - line[0][i]) % 3 for i in (*row, g, h)]
            assert len(set(diff[:4])) == 1 and (sum(diff[4:]) + diff[0]) % 3
            cases[len(log[0][-1])] += 1
    print("tested", cases)


def build(n, k, seed, tail=False, thick=False):
    A = graph(n, k + 1)
    g, h = (1 if tail else A[0]), 0
    c = {e: 1 + (e % 2) for e in A if e not in (g, h)} if thick else {2: 1}
    T = affine(crossed(A, g, h), (g, h), c)
    return transformed(printed_rows(len(T) // 3, T), Random(seed))


def earlier():
    _, _, V = base()
    assert [i for i in range(8) if len(set(V[:, i])) != 3] == [7]
    for seed in (37, 38):
        run(0, seed)


def actual():
    markers = []
    for seed in (37, 38):
        C, K = build(38, 2, seed)
        for e in range(76):
            for i in range(3):
                key = K[9 * e + 3 * i + 1]
                W = dense(C, key, [])
                assert W and score(C, W) == 0
        print("every exterior", seed, 228, flush=True)
        for e, missing in enumerate((None, 1, 2, None), 76):
            log = []
            keys = [K[9 * e + 3 * i + 1] for i in range(3)]
            for i, key in enumerate(keys):
                W = choose(C, key, log)
                if missing == i:
                    assert W is False
                else:
                    assert W and score(C, W) == 0
                    V = W | {len(W) + 1: 0, len(W) + 2: 0}
                    assert [score(force(C, j), V) for j in keys] == [
                        int(a != i) for a in range(3)
                    ]
                    if e == 77 and i == 0:
                        D = Selector(V, force(C, key), seed - 37)
                        j = 2 * len(V)
                        assert D.variables[j : j + 2] == bytes((38 - seed, seed - 37))
                        probe(Field(D.Q), D)
                        markers.append(D.variables[j + 1])
            print("loop", seed, e, keys, missing, flush=True)
        for n, k in ((38, 2), (51, 3), (59, 4), (101, 7), (171, 12)):
            for tail, thick, j in [(True, True, 1), (True, False, 0), (False, True, 0)]:
                C, K = build(n, k, seed, tail, thick)
                keys = [K[9 * (2 * n + 4 * j + 1) + 3 * i + 1] for i in range(3)]
                log = []
                words = [choose(C, key, log) for key in keys]
                if tail:
                    assert all(words)
                else:
                    assert words.count(False) == 1
                for W, key in zip(words, keys):
                    if W is not False:
                        assert W and score(C, W) == 0 and W[abs(key)] == int(key > 0)
                print(
                    "growing",
                    seed,
                    n,
                    k,
                    len(C),
                    tail,
                    thick,
                    keys,
                    [i for i, W in enumerate(words) if not W],
                    log[1][0],
                    flush=True,
                )
    calls(packet(), markers)


if __name__ == "__main__":
    controls()
    earlier()
    compact()
    random_probes()
    actual()
