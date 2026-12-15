"""Proof degree of an omitted pair on the step-one step-two cycle.

The signed charts and their word reader are the earlier controls.  In the
lower bound we map every new option to an affine form on the 12-cell
chart, then check the image of each row against the quadratic closure.
"""

import sys
from itertools import combinations, product

import numpy as np
from checking_all_projections_of_two_separate_ternary_pins import (
    affine,
    both,
    crossed,
    force,
    manifest,
    pins,
    score,
    separated,
)
from finding_a_cover_by_one_ternary_equation_per_square import STATES
from one_link_or_two_interior_colours_on_a_single_tour import multiple_cubes
from quadratic_survival_by_five_blocks_of_ternary_moments import matrix
from rainbow_matchings_in_the_compact_sat_source import RainbowSource
from ternary_cubic_closure_after_the_signed_choice_totals import (
    Closure,
    buckets,
    reduce_affine,
)
from ternary_cubic_closure_after_the_signed_choice_totals import both as products


def charts(r):
    n, g, h, e, f, D, _ = separated(r)
    A = manifest(n)[0]
    d = D.copy()
    d[g], d[h] = d[h], d[g]
    yield "native", affine(crossed(A, g, h), (g, h), d), [((e,), 0), ((f,), 1)]
    U = affine(A, (), D)
    B = [((e, g, h), 0), ((f, g, h), 1)]
    yield "free", U, B
    yield "anchor", U, B + [((g,), 0)]


def compare(cubic):
    for name, T, equations in charts(2):
        N = matrix(T, equations)
        d = N.shape[1] - 1
        two = Closure(d, 2, products(T, N))
        print(name, d, two.summary())
        assert 1 not in two.tab
        if cubic:
            three = Closure(d, 3, products(T, N))
            print("native cubic", name, three.summary())
            assert 1 in three.tab


def projected(n, extra):
    # Eliminate exactly the affine equations. No automatic power reductions.
    m = n // 2
    I = np.eye(n + 2, dtype=int)
    U, t, c = I[:n], I[n], I[n + 1]
    rows = [sum(U), sum(U[:m]) + U[m - 1] + t, U[-1] + t + c]
    if extra:
        rows += [U[0], U[-2] + t - c]
    P = reduce_affine(np.array(rows))
    F = [
        ((U[i] + t - int(i >= m) * c) @ P % 3, U[(i + 1) % n] @ P % 3, 0)
        for i in range(n)
    ]
    a = Closure(P.shape[1] - 1, 2, F)
    b = Closure(P.shape[1] - 1, 3, F)  # even without field rows
    assert 1 not in a.tab and 1 in b.tab
    print("projected", n, extra, a.summary(), b.summary())


def stronger():
    # a0=b0=0, (a10,b10)=(2-t,1), (a11,b11)=(2,t), b9=-t.
    _, T, equations = next(charts(2))
    P = equations + [((0,), 0), ((1,), 0), ((22,), 2), ((20, 23), 2), ((19, 23), 0)]
    N = matrix(T, P)
    cap = Closure(N.shape[1] - 1, 2, products(T, N))
    print("strengthened", cap.summary())
    assert cap.summary() == (1035, [208, 675], False)
    return N, cap


def inside(t, w, b, charge):
    # A new cell ending in b with jump w and preceding jump w.
    # Shifted arrivals: a_prev-charge, b_prevprev+charge.
    a = (b + w) % 3
    prev = (b - w + t) % 3
    pp = (prev - w + t) % 3
    first, second = (prev + w - charge) % 3, (pp + charge) % 3
    assert (first + second - a - b) % 3 == 0
    assert (first - second) * (a - b) % 3 == 0
    return (a, (b + 2) % 3, *STATES[first, (second + 1) % 3, a, (b + 2) % 3])


def section(r, N):
    n = 6 * r
    count = 3 * (r - 2)
    # Place one run after old cell 0 and another just before old 11.
    keep = [0] + [None] * count + list(range(1, 11)) + [None] * count + [11]
    assert len(keep) == n
    U = np.zeros((18 * n + 1, N.shape[1]), dtype=int)
    U[-1] = N[-1]

    def links(k, j):
        return (2 * j, 2 * j + 1, *(2 * k + 4 * j + i for i in range(4)))

    for j, i in enumerate(keep):
        if i is not None:
            for e, f in zip(links(n, j), links(12, i)):
                U[3 * e : 3 * e + 3] = N[3 * f : 3 * f + 3]
        else:
            for t in range(3):
                if j <= count:
                    w, b = 0, -j * t
                else:
                    q = j - (10 + count)
                    w, b = 1 - t, 1 + q * (1 + t)
                for e, x in zip(links(n, j), inside(t, w % 3, b % 3, int(j > count))):
                    U[3 * e + x] += N[3 * 23 + (t + 2) % 3]
    return U % 3


def check_section(r, N, cap):
    _, T, request = next(charts(r))
    U = section(r, N)
    i, j = np.triu_indices(N.shape[1] - 1)

    def check(x, y):
        z = np.outer(x, y)
        p = (
            np.concatenate(
                ([z[-1, -1]], z[:-1, -1] + z[-1, :-1], z[i, j] + z[j, i] * (i != j))
            )
            % 3
        )
        assert len(p) == cap.n
        masks = tuple(
            int.from_bytes(np.packbits(p == d, bitorder="little"), "little")
            for d in (1, 2)
        )
        assert cap.reduced(masks) == (0, 0)

    for a in range(3):
        for row in buckets(T, range(len(T)), a).values():
            check(sum(U[k] for k in row) - U[-1], U[-1])
            for x, y in combinations(row, 2):
                check(U[x], U[y])
    for x in U[:-1]:
        check(x, x - U[-1])
    for (e,), v in request:
        check(U[3 * e + (v + 2 * (e % 2)) % 3] - U[-1], U[-1])
    print("section", 6 * r, len(T))


def recovered(C, request):
    # Forget the row and variable names. Use exactly the two signed units.
    from importing_individual_totals_on_a_signed_cubic_colour_pin import requested_index

    M = RainbowSource(C)
    T = M.triples
    I = np.eye(len(T) + 1, dtype=int)
    rows = [
        sum(I[i] for i in R) - I[-1]
        for j in range(3)
        for R in buckets(T, range(len(T)), j).values()
    ]
    rows += [I[requested_index(M, x)] - I[-1] for x in request]
    N = reduce_affine(np.array(rows))
    cap = Closure(N.shape[1] - 1, 2, products(T, N))
    print("recovered", len(C), request, cap.summary())
    assert 1 not in cap.tab
    return M


def signed(r, seed):
    *F, expected = separated(r)
    C, (a, b) = pins(*F, seed)
    answers = {}
    for i, j in product(range(3), repeat=2):
        W = both(C, (a[i], b[j]), [], try_plane=True)
        if (i, j) not in expected:
            assert W is False
            continue
        assert W and score(C, W) == 0
        V = W | {len(W) + k: 0 for k in range(1, 5)}
        parent = force(C, a[i])
        assert [score(force(parent, B), V) for B in b] == [
            int(k != j) for k in range(3)
        ]
        answers[i, j] = V
    assert set(answers) == expected
    for u, v in [(1, 0), (0, 1), (1, 1), (1, 2)]:
        assert {(u * x + v * y) % 3 for x, y in answers} == {0, 1, 2}
    cubes = None
    if r == 2:
        cubes = multiple_cubes(C, recovered(C, (a[0], b[1])), (a[0], b[1]))
        assert cubes == 280
    print("signed", len(C), seed, a, b, cubes)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions")
    N, cap = stronger()
    for r in (2, 3, 4, 9, 25):
        check_section(r, N, cap)
    for n, extra in ((12, False), (12, True), (18, False), (24, False)):
        projected(n, extra)
    for r in (2, 3, 25):
        for seed in (37, 38):
            signed(r, seed)
    compare("--full-native" in sys.argv)
