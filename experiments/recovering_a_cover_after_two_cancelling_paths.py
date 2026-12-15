"""A signed family where the older path candidate fails twice."""

from checking_the_printed_losses_after_matching_graphic_choices import (
    Field,
    Selector,
    calls,
    controls,
    packet,
    probe,
    score,
)
from lifting_the_three_colour_trials_to_every_signed_row import prior, force
from rainbow_matchings_in_the_compact_sat_source import RainbowSource
from closing_two_paths_by_extending_prescribed_colours import read as finish
from random import Random
from a_false_colour_with_nonnegative_symmetric_pairs import cuts, graphs
from check_unconditioned_three_occurrence_native_sources import transformed
from choosing_one_signed_cover_by_two_matching_parities import read
from rainbow_matchings_in_the_compact_sat_source import printed_rows
import networkx as nx

I = (0, 1, 2)
A = (0, 2, 1)
B = (1, 0, 2)
C = (1, 2, 0)


def torus(w, tags):
    T = []
    for i in range(w):
        for j in range(w):
            a = 2 * (i * w + j)
            arc = [
                (a, 2 * (((i + 1) % w) * w + j), tags.get((i, j), I)),
                (a + 1, 2 * (i * w + (j + 1) % w) + 1, I),
            ]
            for u, v, p in arc + [
                (a + x, a + y, I) for x in range(2) for y in range(2)
            ]:
                e = len(T) // 3
                T.extend((3 * u + c, 3 * v + d, e) for c, d in enumerate(p))
    return T


def check(w, T):
    """Use original coordinates only for the two independent controls."""
    n = len(T) // 3
    X = nx.Graph()
    Y = nx.Graph()
    zero = []
    majority = []
    for e in range(n):
        i, j = divmod(e // 6, w)
        x, y, _ = T[3 * e]
        u, v = x // 3, ~(y // 3)
        t = e % 6
        # Off-diagonal internal zero matches keep rows and columns separate.
        # Two diagonal cell switches merge two rows via one column.
        z = t in ((2, 5) if i == 1 and j in (0, 2) else (3, 4))
        if z:
            zero.append((u, v))
        elif e not in (0, 6):
            X.add_edge(u, v, e=e)
        # Row two uses internal horizontal pairs in every other column.
        if e in (0, 6, 12):
            continue
        m = (
            (t == 0 and j != 2)
            or (t == 2 and i != 0 and j == 2)
            or (t == 1 and (i or j == 1))
            or (
                i == 0
                and (
                    (j == 1 and t == 3)
                    or (j == 2 and t == 4)
                    or (j not in (1, 2) and t == 5)
                )
            )
        )
        if m:
            majority.append((u, v))
        else:
            Y.add_edge(u, v)
    assert len(set(sum((list(x) for x in zero), []))) == 2 * len(zero) == 4 * w * w
    parts = list(nx.connected_components(X))
    paths = [V for V in parts if any(X.degree(u) == 1 for u in V)]
    assert len(paths) == 2
    for V in paths:
        # The two ends left by the same exceptional link are joined.
        ends = {u for u in V if X.degree(u) == 1}
        k = 0 if 0 in V else 6
        x, y, _ = T[3 * k]
        assert ends == {x // 3, ~(y // 3)}
        assert any(d["e"] == 12 for a, b, d in X.subgraph(V).edges(data=True)) == (
            k == 0
        )
    occ = [u for e in majority for u in e]
    for e, c in ((0, 2), (6, 1), (12, 2)):
        x, y, _ = T[3 * e + c]
        if x % 3 == 2:
            occ.append(x // 3)
        if y % 3 == 2:
            occ.append(~(y // 3))
    assert len(set(occ)) == len(occ) == 4 * w * w
    faces = sum(
        all(Y.degree(u) == 2 for u in V) and len(V) == 4
        for V in nx.connected_components(Y)
    )
    assert faces >= (w - 1) ** 2
    print("two bad paths, free circles", w, sorted(len(x) - 1 for x in paths), faces)


def live(w):
    T = torus(w, {(0, 0): B, (0, 1): C, (0, 2): A})
    q = len(T) // 3
    check(w, T)
    for G in graphs(T):
        assert cuts(G) == (len(G), len(G), 0)
    last = []
    for seed in (37, 38):
        R, K = transformed(printed_rows(q, T), Random(seed))
        prior(RainbowSource(R))
        L = []
        assert read(R, K[7], L) is None and "incompatible" in L
        H = []
        W = finish(R, K[7], H)
        assert W and H[-1] == ((2, 1, 0), "word")
        X = W | {len(W) + 1: 0, len(W) + 2: 0}
        assert [score(force(R, K[v]), X) for v in (1, 4, 7)] == [1, 1, 0]
        print("restored", w, seed, len(R), K[7], L, H, flush=True)
        if w == 4:
            S = Selector(X, force(R, K[7]), seed - 37)
            j = 2 * len(X)
            assert S.variables[j : j + 2] == bytes((38 - seed, seed - 37))
            probe(Field(S.Q), S)
            last.append(S.variables[j + 1])
    return last


if __name__ == "__main__":
    controls()
    for w in (3, 4, 5, 6):
        if w == 4:
            last = live(w)
        else:
            live(w)
    calls(packet(), last)
