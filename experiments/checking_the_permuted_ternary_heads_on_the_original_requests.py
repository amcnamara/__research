"""Check the stretch decomposition, physical signs, and its exact limitation."""

from collections import Counter
from itertools import permutations
from random import Random

from checking_the_actual_prefixes_on_a_single_alternating_tour import (
    Field,
    Selector,
    calls,
    controls,
    diagram,
    force,
    packet,
    printed_rows,
    probe,
    samples,
    score,
    shore,
    simple,
    slots,
    span,
    support,
    transformed,
)
from reading_a_ternary_arc_when_two_negative_links_cancel import crossed
from reading_three_unavoidable_reversals_on_a_ternary_chart import read, three
from reading_three_unavoidable_reversals_on_a_ternary_chart import solve as bounded
from spanning_positive_tours_after_permuting_separated_heads import (
    basis,
    chart,
    measurement,
    three_tail,
)
from spanning_ternary_flows_on_a_single_circulant_tour import order


def twist(lengths, Q):
    n = sum(lengths)
    p = [(i + 2) % n for i in range(n)]
    marks = [sum(lengths[:i]) for i in range(len(lengths))]
    for a, j in zip(marks, Q):
        p[a] = (marks[j] + 2) % n
    return p


def family(d, early=False):
    # Early is the 6,480-clause circumference control.
    k = d * d
    m, s = (8, 1) if early else (5, d - 1)
    P = diagram(twist([m] * k, [(j + s) % k for j in range(k)]))
    A = [w for r in P for w in r[:2]]
    N = (6, 6 + 2 * m, 6 + 4 * m)
    return A, N


def fixture(d, seed, early=False):
    A, N = family(d, early)
    T = three(crossed(A, *N[:2]), N)
    return transformed(printed_rows(len(T) // 3, T), Random(seed))


def cuts(P):
    E = [(e // 2, i, 1) for i, p in enumerate(P) for e in p[:2]]
    n = len(P)
    return shore(E, n, 1) or shore(E, n, 2)


def ranks(P):
    H = chart(P)
    W = list(basis(P, H))
    vectors = {tuple(X[i] for i in range(2 * len(P))) for X in W}
    assert span(vectors) == 1 + len(P)
    return len(W)


def example():
    A = diagram(twist([5, 5], [1, 0]))
    V = support(A)
    assert simple(A) and order(A) is None and chart(A) is None
    assert (len(V), span(V)) == (121, 8)
    print("small cut", sorted(cuts(A)), len(V), span(V))
    P = diagram(twist([5, 5, 5], [1, 2, 0]))
    assert simple(P) and order(P) is None and not cuts(P)
    assert span(samples(P)) == 15
    print("three changes", ranks(P), len(P))
    # A linear functional identically zero even before imposing the local rule.
    a, b, c, d = P[3]
    assert measurement(P, [(a, 1), (b, 1), (c, -1), (d, -1)], 1) is False
    X = measurement(P, [(i, 1) for i in (0, 1, 2)], 1)
    assert X and (X[0] + X[1] + X[2]) % 3 == 1


def diverse():
    rng = Random(5749)
    count = Counter()
    for k in range(3, 8):
        for Q in permutations(range(k)):
            if any(i == j for i, j in enumerate(Q)):
                continue
            p = twist([rng.randrange(3, 7) for i in Q], Q)
            P = diagram(p)
            if not simple(P):
                count["non-simple"] += 1
            elif chart(P) is None:
                assert shore(
                    [(e // 2, i, 1) for i, row in enumerate(P) for e in row[:2]],
                    len(P),
                    1,
                )
                count["two-cut"] += 1
            else:
                assert order(P) is None
                ranks(P)
                count["full"] += 1
    assert count == {"non-simple": 974, "two-cut": 525, "full": 675}, count
    print("rank tests", count)


def original():
    markers = []
    for seed in (37, 38):
        for d, early in [(3, True)] + [(s, False) for s in (3, 4, 5, 7, 9)]:
            A, N = family(d, early)
            if d == 3:
                for p in (A, crossed(A, *N[:2])):
                    assert simple(slots(p)) and not cuts(slots(p))
            C, K = fixture(d, seed, early)
            log = []
            old = read(C, K[58], log, backend=bounded)
            assert old is None
            log = []
            W = read(C, K[58], log, backend=three_tail)
            assert W and score(C, W) == 0
            assert len([s for s in log if s[0] == "signed"]) == 1
            assert log[0][-2:] == (3, 1)
            assert log[1][0] == "pair" and set(log[2][1]) == {0, 1, 2}
            V = W | {len(W) + 1: 0, len(W) + 2: 0}
            assert score(force(C, K[58]), V) == 0
            print("pair", seed, d, len(C), K[58], log[1:3], flush=True)
            if d == 3 and not early:
                assert [score(force(C, K[j]), V) for j in (55, 58, 61)] == [1, 0, 1]
                D = Selector(V, force(C, K[58]), seed - 37)
                i = 2 * len(V)
                assert D.variables[i : i + 2] == bytes((38 - seed, seed - 37))
                probe(Field(D.Q), D)
                markers.append(D.variables[i + 1])
    calls(packet(), markers)


if __name__ == "__main__":
    controls()
    example()
    diverse()
    original()
