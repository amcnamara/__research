"""Exhaustive orientations, signed pins on nongrid cells and transversal checks."""

from collections import Counter
from itertools import permutations, product
from random import Random

import finding_a_cover_by_one_ternary_equation_per_square as f
from check_unconditioned_three_occurrence_native_sources import transformed
from checking_the_signed_ternary_square_witness import C, I, grid
from rainbow_matchings_in_the_compact_sat_source import printed_rows


def all_modes():
    T = grid(3)
    sides, E = f.identify(T)
    data = f.squares(sides, E)
    rows = list(f.port_rows(E, data))
    C, L = f.equations(rows)
    arcs = {e + 1 for _, ports, _ in data for e in ports}
    full = set()
    all_words = set()
    sizes = Counter()
    for choices in product(range(2), repeat=len(data)):
        eq = C + [L[2 * i + j] for i, j in enumerate(choices)]
        basis = {}
        assert all(f.add(basis, t) != 0 for t in eq)
        free = sorted(arcs - basis.keys())
        sizes[len(free)] += 1
        for z in product(range(3), repeat=len(free)):
            sol = f.solution(eq + [f.plus(f.L(i), f.L(0, -v)) for i, v in zip(free, z)])
            assert sol is not None
            J = frozenset(f.lift(E, data, rows, sol))
            assert all(len({T[i][u] for i in J}) == len(E) for u in range(3))
            all_words.add(J)
            if not free:
                full.add(J)
    return sizes, full, all_words


def chart(n, rng, tagged):
    # Circulant macro edges of offsets one and two. At 5 this is K5.
    T = []
    P = list(permutations(range(3)))
    for i in range(n):
        for u, v, d in [
            (2 * i + j, 2 * ((i + j + 1) % n) + j, rng.choice(P) if tagged else I)
            for j in range(2)
        ] + [
            (2 * i + x, 2 * i + y, C if x == y == 0 else I)
            for x, y in product(range(2), repeat=2)
        ]:
            e = len(T) // 3
            T.extend((3 * u + c, 3 * v + b, e) for c, b in enumerate(d))
    return T


def check_other():
    R = Random(173)
    count = Counter()
    for n in range(5, 12):
        for trial in range(48):
            T = chart(n, R, trial != 0)
            J = f.search(T, None, [], circuit=False)
            if J is False:
                count["impossible"] += 1
                assert f.slope(*f.identify(T), None) is False
                continue
            assert (
                J
                and len(J) == 6 * n
                and all(len({T[i][d] for i in J}) == 6 * n for d in range(3))
            )
            count["word"] += 1
            if trial == 0:
                for j in range(len(T)):
                    J = f.search(T, j, [], circuit=False)
                    assert j in J and all(
                        len({T[i][d] for i in J}) == 6 * n for d in range(3)
                    )
                    count["balanced pins"] += 1
            if trial in (1, 2):
                for seed in (37, 38):
                    M, _ = transformed(printed_rows(len(T) // 3, T), Random(seed))
                    assert f.read(M, circuit=False)
                    count["signed"] += 1
    print("circulant", sorted(count.items()))
    for w in (3, 4):
        T = grid(w, I)
        for seed in (37, 38):
            M, _ = transformed(printed_rows(len(T) // 3, T), Random(seed))
            W = f.read(M, circuit=False)
            assert W if w == 3 else W is False
    print("balanced grids 3 hit, 4 empty")


def optimal():
    R = Random(218)
    paths = Counter()
    for n in range(1, 7):
        for trial in range(60):
            dim = R.randrange(1, n + 3)

            def row(dim=dim):
                return f.total(*(f.L(i, R.randrange(3)) for i in range(1, dim + 1)))

            base = [row() for _ in range(R.randrange(dim))]
            options = [row() for _ in range(2 * n)]
            I, steps = f.choose(base, options)
            paths.update(steps[1:])
            B = {}
            for r in base:
                f.add(B, r)
            assert len({i // 2 for i in I}) == len(I)
            J = B.copy()
            assert all(f.add(J, options[i]) > 0 for i in I)
            best = 0
            for pick in product(range(2), repeat=n):
                A = B.copy()
                for i, j in enumerate(pick):
                    f.add(A, options[2 * i + j])
                best = max(best, len(A) - len(B))
            assert best == len(I)
    print("360 exact transversal sizes", sorted(paths.items()))


if __name__ == "__main__":
    S, H, B = all_modes()
    assert S == {0: 270, 1: 222, 2: 20} and len(H) == 1 and len(B) == 155
    assert sum(0 in J for J in H) == 0 and sum(0 in J for J in B) == 31
    assert set(range(162)) - set().union(*B) == {33, 4, 5, 12, 15, 27}
    print("ranks", sorted(S.items()), len(H), len(B), "singular-only", 31)
    optimal()
    check_other()
