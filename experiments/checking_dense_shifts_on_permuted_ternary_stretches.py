"""Check directions in arbitrary offsets, then recover physical ternary choices."""

from itertools import permutations

from checking_affine_ternary_words_before_and_after_rejoining import (
    Field,
    Random,
    Selector,
    basis,
    calls,
    controls,
    force,
    packet,
    printed_rows,
    probe,
    score,
    span,
    transformed,
)
from checking_the_permuted_ternary_heads_on_the_original_requests import (
    diagram,
    slots,
    twist,
)
from reading_a_ternary_arc_when_two_negative_links_cancel import crossed
from reading_a_ternary_arc_without_a_common_centre import affine, read
from testing_the_actual_affine_values_on_two_step_links import solve as ring
from varying_one_affine_reading_after_permuting_distant_heads import (
    acquire,
    chart,
    legal,
    lines,
    measurement,
    shifts,
    solve,
)


def manifest(d, m=8):
    k = d * d
    P = diagram(twist([m] * k, [(j + d - 1) % k for j in range(k)]))
    A = [x for R in P for x in R[:2]]
    r = (2 * m * k - 2) % 3 + 1
    return A, (6, 7), 2 * (3 + r)


def fixture(d, seed, m=8, dense=False, ring=False):
    A, N, z = manifest(d, m)
    if ring:
        n = d * d * m
        A = [e for row in diagram([(i + 2) % n for i in range(n)]) for e in row[:2]]
    c = {i: 1 + (i + 1) % 2 for i in range(len(A)) if i not in N} if dense else {z: 1}
    T = affine(crossed(A, *N), N, c)
    return transformed(printed_rows(len(T) // 3, T), Random(seed))


def short():
    A, _, _ = manifest(3, 6)
    P = slots(A)
    H = chart(P)
    d = {}
    S, _, _, U, *_ = H
    for j, s in enumerate(S):
        for i, v in enumerate((0, 0, 1, 1, 2, 2)):
            d[U[(s + 2 + i) % len(U)][0]] = -v % 3
            d[U[(s + 1 + i) % len(U)][1]] = v
    assert not acquire(P, d) and all(r[-1] is None for r in shifts(d, H))
    assert legal(P, d, {e: 0 for e in d})
    print(
        "six", sum(d.values()) % 3, [e[-1] for e in shifts(d, H)], bool(acquire(P, d))
    )


def diverse():
    rng = Random(1767)
    good, bad = 0, 0
    for k in range(3, 8):
        for Q in permutations(range(k)):
            if any(i == v for i, v in enumerate(Q)):
                continue
            P = diagram(twist([rng.randrange(7, 11) for i in Q], list(Q)))
            n = len(P)
            d = {i: rng.randrange(3) for i in range(2 * n - 1)}
            d[2 * n - 1] = -sum(d.values()) % 3
            got = acquire(P, d)
            if not got:
                bad += 1
                continue
            B, z, H, data, _ = got
            L = list(lines(B, z, H, data))
            A = set()
            for X, Y, Z in L:
                assert all((X[k] + Y[k] + Z[k]) % 3 == 0 for k in X)
                A.add(tuple((Y[i] - X[i]) % 3 for i in range(2 * n)))
            assert span(A) == n + 1, (k, Q, H[:3], n, span(A))
            good += 1
        print(k, good, bad, flush=True)
    assert (good, bad) == (675, 1499)


def conserved():
    A, N, z = manifest(3)
    P = slots(A)
    d = {i: int(i in (*N, z)) for i in A}
    a, b, c, f = next(row for row in P if (d[row[0]] + d[row[1]]) % 3)
    r = [(a, -1), (b, -1), (c, 1), (f, 1)]
    for j in range(3):
        log = []
        X = measurement(P, d, r, j, log)
        if j == (d[a] + d[b]) % 3:
            assert X and log[0][0] == "fixed"
        else:
            assert X is False
    d[z] = 2
    assert measurement(P, d, r, 0, []) is False


def public():
    markers = []
    for seed in (37, 38):
        for d in (3, 4, 6, 9):
            for dense in (False, True):
                C, K = fixture(d, seed, dense=dense)
                labels = [K[37 + 3 * v] for v in range(3)]
                ringC, ringK = fixture(d, seed, ring=True)
                assert labels == [ringK[37 + 3 * v] for v in range(3)]
                common = []
                earlier = []
                for v, key in enumerate(labels):
                    log = []
                    W = read(C, key, log, backend=solve)
                    assert W and score(C, W) == 0
                    assert log[-1][0] == "lines" and len(set(log[-1][-1])) == 3
                    common.append(log)
                    V = W | {len(W) + 1: 0, len(W) + 2: 0}
                    assert [score(force(C, k), V) for k in labels] == [
                        int(i != v) for i in range(3)
                    ]
                    if d == 3:
                        assert read(C, key, []) is None
                        ll = []
                        Y = basis(C, key, ll)
                        assert Y and score(C, Y) == 0
                        earlier.append(ll[-1][:3])
                        if not dense:
                            Z = read(ringC, key, [], backend=ring)
                            assert Z is False if not v else Z and score(ringC, Z) == 0
                            if not v:
                                D = Selector(V, force(C, key), seed - 37)
                                j = 2 * len(V)
                                assert D.variables[j : j + 2] == bytes(
                                    (38 - seed, seed - 37)
                                )
                                probe(Field(D.Q), D)
                                markers.append(D.variables[j + 1])
                assert common[0][-1] == common[1][-1] == common[2][-1]
                print(
                    "signed",
                    seed,
                    d,
                    len(C),
                    dense,
                    labels,
                    common[0][-1],
                    earlier,
                    flush=True,
                )
    calls(packet(), markers)


if __name__ == "__main__":
    controls()
    short()
    diverse()
    conserved()
    public()
