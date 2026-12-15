"""One free terminal and the conservation rank on an arbitrary connected macro graph."""

from collections import Counter
from itertools import permutations, product
from random import Random

import finding_a_cover_by_one_ternary_equation_per_square as f
import networkx as nx
from choosing_signed_squares_on_both_sides_of_a_two_edge_cut import components, fixed
from lifting_a_signed_reading_over_a_cactus_of_square_pieces import grid, missing


def open_rows(E, D, e):
    rows = list(f.port_rows(E, D))
    for j, (inside, ports, h) in enumerate(D):
        if e in ports[:2]:
            k = ports.index(e)
            # The split edge retains its left reading. Use a fresh name
            # for the right reading in its own vertex's frame.
            A = h[k]
            rows[j] = tuple(
                f.plus(f.L(len(E) + 1, A[1] - A[0]), f.L(0, A[0])) if k == i else r
                for i, r in enumerate(rows[j])
            )
            return rows
    raise ValueError("internal occurrence")


def open_basis(E, D, e, which):
    rows = open_rows(E, D, e)
    C, L = f.equations(rows)
    first, last = [e, len(E)][:: 1 - 2 * which]
    chosen, _ = f.choose(C + [fixed(first, 0)], L)
    assert len(chosen) == len(rows)
    line = C + [L[j] for j in chosen]
    W = []
    for x in range(3):
        s = f.solution(line + [fixed(first, x)])
        assert s is not None
        # Keep all actual boundary and internal readings.
        states = [tuple(f.value(r, s) for r in quad) for quad in rows]
        assert all(t in f.STATES for t in states)
        W.append((f.value(f.L(last + 1), s), states))
    assert sum(y for y, R in W) % 3 == 0
    return W


def picture(T, e):
    sides, E = f.identify(T)
    D = f.squares(sides, E)
    rows = open_rows(E, D, e)
    C, L = f.equations(rows)
    live = set()
    sizes = Counter()
    for a in product(range(2), repeat=len(rows)):
        R = C + [L[2 * i + j] for i, j in enumerate(a)]
        opts = {
            (x, y)
            for x, y in product(range(3), repeat=2)
            if f.solution(R + [fixed(e, x), fixed(len(E), y)]) is not None
        }
        sizes[len(opts)] += 1
        live.update(opts)
    for i in range(2):
        for x, (y, _) in enumerate(open_basis(E, D, e, i)):
            assert ((y, x) if i else (x, y)) in live
    print("terminal", len(E), e, sorted(live), sorted(sizes.items()))
    return live


def random_graph(n, R):
    # Loops and parallel macro arcs are both permitted.
    P = list(permutations(range(3)))
    target = list(range(2 * n))
    while True:
        R.shuffle(target)
        if nx.is_connected(nx.Graph((i // 2, j // 2) for i, j in enumerate(target))):
            break
    E = []
    D = []
    for i, j in enumerate(target):
        a = R.choice(P)
        E.append((i, 2 * n + j, {(x, y): 3 * i + x for x, y in enumerate(a)}))
    for j in range(n):
        tag = len(E)
        for x, y in product(range(2), repeat=2):
            E.append(
                (
                    2 * j + x,
                    2 * n + 2 * j + y,
                    {
                        (a, (a + int(not (x or y))) % 3): 3 * len(E) + a
                        for a in range(3)
                    },
                )
            )
        internal = tuple(range(tag, tag + 4))
        out = (2 * j, 2 * j + 1)
        D.append(
            (
                internal,
                tuple(target.index(z) for z in out) + out,
                f.normalize(E, internal),
            )
        )
    return E, D


def test_rank():
    R = Random(811)
    stats = Counter()
    for n in range(1, 16):
        for _ in range(32):
            E, D = random_graph(n, R)
            arcs = {
                i: (u // 2, (v - 2 * n) // 2) for i, (u, v, p) in enumerate(E[: 2 * n])
            }
            blocks, _, _ = components(n, arcs)
            stats["split"] += int(len(blocks) > 1)
            C, L = f.equations(list(f.port_rows(E, D)))
            I, steps = f.choose(C, L)
            assert len(I) == n
            stats["closed"] += 1
            stats["exchanges"] += len(steps) - 1
            e = R.randrange(2 * n)
            maps = [tuple(y for y, _ in open_basis(E, D, e, k)) for k in (0, 1)]
            stats["open"] += 2
            stats["both constant"] += int(all(len(set(p)) == 1 for p in maps))
    print("directed fixtures", sorted(stats.items()))


def compare():
    from choosing_signed_squares_on_both_sides_of_a_two_edge_cut import solve

    R = Random(179)
    stats = Counter()
    for n in range(1, 5):
        for _ in range(7):
            E, D = random_graph(n, R)
            rows = list(f.port_rows(E, D))
            # Directly assign each external occurrence, without choosing lines.
            words = set()
            for x in product(range(3), repeat=2 * n):
                s = f.total(f.L(0), *(f.L(i + 1, c) for i, c in enumerate(x)))
                if all(tuple(f.value(r, s) for r in row) in f.STATES for row in rows):
                    words.add(frozenset(f.lift(E, D, rows, s)))
            for j in range(3 * len(E)):
                J = solve(E, D, j, [], limit=8)
                if any(j in W for W in words):
                    assert J and frozenset(J) in words and j in J
                    stats["word"] += 1
                else:
                    assert J is False
                    stats["empty"] += 1
    print("all occurrence pins", sorted(stats.items()))


if __name__ == "__main__":
    F = set(product(range(3), repeat=2))
    assert picture(missing(), 0) == F - {(1, 0)}
    assert picture(grid(3), 0) == picture(grid(3), 6) == F
    assert picture(grid(3), 1) == {(i, i) for i in range(3)}
    test_rank()
    compare()
