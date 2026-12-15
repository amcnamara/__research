"""Count many genuine covers separately from the public one-word search."""

from itertools import combinations
import networkx as nx

from checking_the_printed_losses_after_matching_graphic_choices import (
    Field,
    Selector,
    calls,
    controls,
    packet,
    probe,
    score,
)
from complete_the_signed_triples_by_cubic_linear_algebra import cubic
from lifting_the_three_colour_trials_to_every_signed_row import force, prior
from rainbow_matchings_in_the_compact_sat_source import projection, RainbowSource
from itertools import permutations
from random import Random

from a_false_colour_with_nonnegative_symmetric_pairs import cuts, graphs
from rainbow_matchings_in_the_compact_sat_source import printed_rows
from check_unconditioned_three_occurrence_native_sources import transformed
from choosing_one_signed_cover_by_two_matching_parities import read

I, A, B, C, D, E = list(permutations(range(3)))


def make(width):
    # Each cell in either torus consists of two left and two right vertices.
    # Two directed links, into and out of the origin, are opened per torus.
    def site(k, x, y, t):
        return 2 * (k * width**2 + (x % width) * width + y % width) + t

    def cell(k, x, t=0):
        return site(k, x, 0, t)

    arcs = [
        (cell(0, 0), cell(1, 1), B),
        (cell(0, -1), cell(1, 0), E),
        (cell(1, -1), cell(0, 1), A),
        (cell(1, 0), cell(0, 0), I),
    ]
    for k in range(2):
        for i in range(width):
            for j in range(width):
                a = site(k, i, j, 0)
                arcs.extend((a + x, a + y, I) for x in range(2) for y in range(2))
                if j or i not in (0, width - 1):
                    arcs.append((a, site(k, i + 1, j, 0), I))
                arcs.append((a + 1, site(k, i, j + 1, 1), I))
    return [
        (3 * u + c, 3 * v + d, e)
        for e, (u, v, p) in enumerate(arcs)
        for c, d in enumerate(p)
    ]


def cube(T, w):
    # Keep vertical and off-axis horizontal links. In row zero
    # use one internal link on each nonorigin cell, plus the return j.
    # Work in the original naming to check independent cycles.
    Q = nx.Graph()
    M = set()
    for x, y, e in T[::3]:
        if e < 2:
            continue
        a, b = x // 3, y // 3
        i = (a // 2) // w % w
        j = (a // 2) % w
        if e == 3 or (
            e != 2
            and (
                (a // 2 != b // 2 and (j or a % 2))
                or (a == b and a % 2 == 0 and not j and i)
            )
        ):
            M.add(e)
        else:
            Q.add_edge(a, ~b, e=e)
    left = [T[3 * e][0] // 3 for e in M] + [0]
    right = [T[3 * e][1] // 3 for e in M] + [2 * w * w]
    assert sorted(left) == sorted(right) == list(range(4 * w * w))
    assert sorted(dict(Q.degree).values()) == [1, 1] + [2] * (8 * w * w - 2)
    a, b = [u for u, d in Q.degree if d == 1]
    assert a * b < 0
    path = nx.shortest_path(Q, a, b)
    assert 2 in {Q[x][y]["e"] for x, y in zip(path, path[1:])}
    t = sum(1 for V in nx.connected_components(Q) if len(V) == 4 and a not in V)
    assert t >= 2 * w * (w - 1)
    print("free circles", w, t, "different matchings at least", 2 ** (2 * w * w - 2))


def test(w):
    T = make(w)
    q = len(T) // 3
    G = graphs(T)
    for g in G:
        assert cuts(g) == (len(g), len(g), 0)
    cube(T, w)
    R = [t for t in T if all(x != y for x, y in zip(t, T[2]))]
    for a, b in combinations(range(3), 2):
        assert len(projection(R, range(len(R)), a, b)[0]) == q - 1
    L = []
    assert cubic(T, q, (0,), log=L) is None
    print("graphs", q, [len(g) for g in G], "projections", q - 1, L)
    last = []
    for seed in (37, 38):
        C0, K = transformed(printed_rows(q, T), Random(seed))
        prior(RainbowSource(C0))
        literals = [K[3 * i + 1] for i in range(3)]
        for i, v in enumerate(literals):
            H = []
            W = read(C0, v, H, audit=True)
            assert W is not None and bool(W) == (i != 2)
            print("pin", seed, len(C0), v, bool(W), H, flush=True)
            if not W:
                continue
            X = W | {len(W) + 1: 0, len(W) + 2: 0}
            assert [score(force(C0, y), X) for y in literals] == [
                int(i != j) for j in range(3)
            ]
            if w == 4 and i == 0:
                S = Selector(X, force(C0, v), seed - 37)
                j = 2 * len(X)
                assert S.variables[j : j + 2] == bytes((38 - seed, seed - 37))
                probe(Field(S.Q), S)
                last.append(S.variables[j + 1])
        if w == 3:
            assert read(C0)
    return last


if __name__ == "__main__":
    controls()
    test(3)
    calls(packet(), test(4))
