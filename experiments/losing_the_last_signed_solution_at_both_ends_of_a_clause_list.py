"""A connected pair of controlled losses and a direct order change.

Four pigeons and three holes. One collision is allowed if every marked
literal is true. The binary collision clauses are printed with both signs
of a separate variable to give proper triples throughout.
"""

from itertools import combinations, product

import choosing_the_next_pair_from_unfinished_signed_clauses as signed
import sifting_live_prefixes_with_products_of_unfinished_clauses as binary
import testing_parity_equations_on_unfinished_clause_products as odd


def instance(r, easy=False, dead=False):
    assert r >= 2
    # First r+1, ending r. First two positions force 1,0.
    n = 2 * r + 14
    special = r + 8
    marks = [*range(1, r + 2), *range(n - r + 1, n + 1)]
    wanted = [i != 1 for i in range(2 * r + 1)]
    if easy:
        wanted = [i == 0 for i in range(2 * r + 1)]
    labels = [v if b else -v for v, b in zip(marks, wanted, strict=True)]
    if dead:
        labels[-1] = -labels[0]

    def place(i, j):
        return r + 2 + 3 * i + j + int(i >= 2)

    C = [tuple(place(i, j) for j in range(3)) for i in range(4)]
    for j in range(3):
        for i, h in combinations(range(4), 2):
            ends = (-place(i, j), -place(h, j))
            C.extend(
                (*ends, a)
                for a in (labels if (i, h, j) == (0, 1, 0) else [special, -special])
            )
    assert all(len(set(map(abs, c))) == 3 for c in C)
    return n, C, marks, tuple(map(int, wanted)), special


def truth(n, C, marks, wanted, special, dead):
    """Enumerate the 13 core bits. Marks are either forced or unconstrained."""
    core = [i for i in range(1, n + 1) if i not in marks]
    assert len(core) == 13 and special in core
    answers = []
    for a in product(range(2), repeat=13):
        fixed = dict(zip(core, a, strict=True))
        for c in C:
            if any(abs(v) in fixed and fixed[abs(v)] == int(v > 0) for v in c):
                continue
            openlit = [v for v in c if abs(v) not in fixed]
            if not openlit:
                break
            assert len(openlit) == 1
            (v,) = openlit
            fixed[abs(v)] = int(v > 0)
        else:
            assert not dead and len(fixed) == n
            assert tuple(fixed[i] for i in marks) == wanted
            w = tuple(fixed[i + 1] for i in range(n))
            assert binary.verifies(C, w)
            answers.append(w)
    assert len(answers) == (0 if dead else 4)
    return answers


def fronts(P, z, C, o, p, d):
    T = P(z, C, o, d)
    seen = {((), T.start)}
    for i in range(3):
        out = set()
        for w, u in seen:
            for b in (0, 1):
                ok = (
                    binary.contains(T.branches[i][b], u)
                    if P is binary.Pass
                    else T.allows(i, b, u)
                )
                if ok:
                    out.add((w + (b,), u & T.options[i][b][0]))
        seen = out
    words = {w for w, _ in seen}
    assert len(words) == 8
    L = list(T.frontier())
    actual = {w for w, _ in L[3]}
    assert actual == set(product(range(2), repeat=3)) - {(1, 1, 1)}
    assert len(L[4]) <= 11
    more = {w for w, _ in L[len(p)]}
    assert (p in more) == (sum(p) <= d)
    return len(more), [len(a) for a in T.K]


def test(r=3, easy=False, dead=False):
    n, C, marks, want, s = instance(r, easy, dead)
    answers = truth(n, C, marks, want, s, dead)
    T = signed.Calls(n, C)
    # All search calls below use the reconstruction from real rails.
    a, F = signed.decode(T.H, 2, T.run(2))
    assert a == n and F == C
    o = list(range(1, n + 1))
    for P, which in [(binary.Pass, binary.cross), (odd.Odd, odd.cross)]:

        def search(z, C, which=which):
            return which(z, C, list(range(1, z + 1)), 2)

        if not easy and not dead:
            for V, p in [(o, want[: r + 1]), (o[::-1], want[-r:][::-1])]:
                count, dims = fronts(P, a, F, V, p, 2)
                print(P.__name__, V[0], count, dims, flush=True)
        Y, ok = signed.labels(a, F, T.t, search)
        hits = T.scores(Y)
        assert all(h[:n] in answers for h in hits)
        assert bool(hits) == ok
        print("signed", T.H, P.__name__, easy, dead, ok, len(hits), flush=True)
        if not easy and not dead:
            assert not ok
            trace = [signed.read(T.H, i, T.run(i), search) for i in range(3)]
            assert trace == [(0, T.D, 0, 1), (0, T.D + 1, 1, 0), (1, T.D + 1, 0, 1)]
            assert {x[:2] for x in answers} == {(1, 0)}
        # Solve with exactly the same two fields and dictionary. Only
        # the order changes. Move the matching positions to the front.
        q = [i for i in o if i not in marks] + marks
        fix = which(n, F, q, 2)
        assert bool(fix) == bool(answers)
        if fix:
            assert fix[1] in answers
        print("order control", bool(fix), flush=True)


if __name__ == "__main__":
    test()
    test(easy=True)
    test(dead=True)
