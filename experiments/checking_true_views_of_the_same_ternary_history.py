"""Exact projections and their cost, at the circuit level of the proof."""

from itertools import product
from random import Random

from answering_small_public_views_of_the_matching_program import (
    Scopes,
    affine,
    close_at,
    ordered,
)
from checking_the_same_ternary_list_before_and_after_the_last_release import chain
from releasing_one_vertex_of_a_programmed_matching import Model, signed, valid


def follows(z, rows):
    return all((sum(z[j] * c for j, c in a.items()) - b) % 3 == 0 for a, b in rows)


def test_affine():
    rng = Random(1854)
    cases = 0
    for h in (2, 3, 4):
        for _ in range(160):
            n = 2 * h
            m = rng.randint(0, h - 1)
            rows = [
                ({i: rng.randrange(3) for i in range(n)}, rng.randrange(3))
                for _ in range(m)
            ]
            pins = {j: rng.randrange(3) for j in range(h, n) if rng.randrange(2)}
            W = affine(h, rows, pins, set(range(h)))
            E = rows + close_at(pins)
            if W is False:
                assert not any(follows(z, E) for z in product(range(3), repeat=n))
            else:
                assert W and follows(W, E) and any(W[:h])
            cases += 1
    print("affine", cases, flush=True)


def all_directions():
    # H=2. One row on X, every T fixed, and no SAT solution.
    M = Model(1, [(1,), (-1,)])
    A = Scopes(M)
    count = 0
    for a, b in ((1, 0), (0, 1), (1, 1), (1, 2)):
        for c, u, v in product(range(3), repeat=3):
            ell = close_at({2: u, 3: v}) + [({0: a, 1: b}, c)]
            W = A.complete({}, ell + ell)
            z = [next(i for i, x in enumerate(row) if signed(W, x)) for row in M.trits]
            assert any(z[:2]) and follows(z, ell)
            count += 1
    assert A.complete({}, [({1: 1}, 1), ({1: 2}, 0)]) is False
    assert A.complete({}, close_at({0: 0, 1: 0})) is None
    assert A.complete({}, close_at({0: 0, 1: 0}), full=True) is False
    at = Scopes(Model(1, [(1,), (-2,)]))
    assert at.complete({}, close_at({0: 0, 1: 0}), full=True)
    assert at.complete({}, close_at({0: 0, 1: 0, 2: 0}), full=True) is False
    # The first XOR reads a real graph digit. Its requested value
    # invalidates the first tree, so the ordered solver must run.
    st = []
    W = A.complete({M.one + 6 * M.h + 1: 0, M.pay[0]: 1, M.digits[0][0]: 1}, stats=st)
    assert W and st
    print("all directions", count, "ordered path", st, flush=True)


def positions():
    rng = Random(1854)
    for s in (2, 3, 5):
        h = 2 * s * s
        M = Model(s, chain(h, 2))
        A = Scopes(M)
        st = []
        for v in (0, h - 1):
            rows = [M.cnf[c] for c in M.windows[v]]
            # Check the digit order with actual unknowns on one edge,
            # arbitrary known operands and both test values.
            slots = M.bits[M.ports[v][0][0]]
            pay = [int(j in (0, h - 1)) for j in range(h)]
            f = [rng.randrange(M.mod + 1) for e in M.edges]
            x = [0] * h
            x[v] = 1
            t = [0] * h
            ans = M.evaluate(x, t, pay, f)
            head = {a for i in M.ports[v] for a in M.bits[i[0]]}
            known = head - set(slots)
            fixed = {m: ans[m] for m in {M.one, *M.digits[v], M.pay[v], *known}}
            for _ in range(4):
                hidden = set(rng.sample(slots, 2))
                pins = fixed | {i: ans[i] for i in slots if i not in hidden}
                expected = {}
                for mask in range(4):
                    value = sum(
                        (
                            ans[j]
                            if j not in hidden
                            else (mask >> sorted(hidden).index(j)) & 1
                        )
                        << i
                        for i, j in enumerate(slots)
                    )
                    e = M.ports[v][0][0]
                    r = (
                        sum(d * (value if i == e else f[i]) for i, d in M.ports[v])
                        - pay[v]
                    )
                    expected[int(r % M.mod <= 8)] = True
                for bit in range(2):
                    w = ordered(rows, pins | {M.test[v]: bit}, A.stage, st, ans)
                    assert (w is not False) == (bit in expected)
            assert (
                A.complete({M.test[v]: 0, M.digits[v][0]: 0, M.digits[v][1]: 0})
                is False
            )
        # Retain seven local trit/readout facts at one vertex.
        W = M.witness([1] * h, [2] * h)
        pins = {
            j: W[j] for j in (*M.digits[h], *map(abs, M.trits[h]), M.pay[0], M.test[0])
        }
        z = A.complete(pins, close_at({i: 0 for i in range(1, h - 1)}))
        assert z and valid(z, M.cnf)
        print("frozen vertex", h, len(st), max(st), "retained", len(pins), flush=True)


if __name__ == "__main__":
    test_affine()
    all_directions()
    positions()
