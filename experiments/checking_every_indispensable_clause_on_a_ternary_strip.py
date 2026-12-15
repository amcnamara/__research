"""Price deletions in both minimal lists from the two original signed files.

Use the existing strip solver on the supplied generating order to recover
every deletion lift. Check its truth on every signed clause. For an omitted
pin the four pairs of fresh pad values leave one different clause unpaid
each time. All other pads can be left at zero.
"""

from itertools import product

from checking_the_last_colour_of_a_ternary_matching import expected, model, sample
from checking_the_ternary_span_and_two_link_transport import graph
from deriving_the_last_option_in_a_minimal_ternary_list import ops
from detecting_both_minimal_forbidden_ternary_lists import read
from finding_a_cover_by_one_ternary_equation_per_square import STATES
from lifting_the_three_colour_trials_to_every_signed_row import force, score
from rainbow_matchings_in_the_compact_sat_source import RainbowSource
from retaining_a_matching_of_requested_ternary_colours import pairs, solve, step
from testing_two_prescribed_readings_on_the_original_dense_clauses import fixture


def trial(m, r, seed):
    n, k, U, q, d = model(m, r)
    L = n // 2
    T = L // 2
    C, J = sample(m, seed, r)
    rows, K = fixture(n, k, d, q[5], q[6], seed)
    assert rows == C
    M = RainbowSource(C)
    rare = {
        core.sites[u.bit_length() - 1] * (-1 if mask & u else 1): i
        for i, (core, (u, mask)) in enumerate(zip(M.source.cores, M.local))
    }
    option = [rare[K[3 * i + 1]] for i in range(18 * n)]
    assert sorted(option) == list(range(18 * n))
    E = graph(n, k + 1)
    I = {j for j in range(L) if expected(j, T, r)}
    assert len(I) == L - 2 * r - 2
    # Every pair of reversed matching wires in this family has zero charge.
    assert not d[q[5]] and not d[q[6]]

    def lift(changes):
        fixed = {e: changes.get(i, 0) for i, e in enumerate(q) if i not in (5, 6)}
        A = solve(U, k, d, q[5], q[6], 0, fixed, [], 0)
        assert A and not (A[q[5]] + A[q[6]]) % 3
        vals = [(A[e] + 2 * (e % 2)) % 3 for e in range(2 * n)]
        for i in range(n):
            x, h = E[2 * i : 2 * i + 2]
            vals.extend(
                STATES[
                    (A[x] + d[x]) % 3, (A[h] + d[h] + 1) % 3, *vals[2 * i : 2 * i + 2]
                ]
            )
        W = M.old_word([option[3 * j + v] for j, v in enumerate(vals)], pay=False)
        assert score(C, W) == 0
        for j, a in enumerate(J):
            assert [i for i, x in enumerate(a) if W[abs(x)] == int(x > 0)] == [A[q[j]]]
        return W

    def lost(W, clauses):
        # One omitted unit gives four individual clause-deletion witnesses.
        bad = set()
        for a, b in product((0, 1), repeat=2):
            bits = {abs(clauses[0][1]): a, abs(clauses[0][2]): b}
            assert min(bits) > len(W)
            (i,) = [
                i
                for i, row in enumerate(clauses)
                if all((bits.get(abs(x), W.get(abs(x))) != int(x > 0)) for x in row)
            ]
            bad.add(i)
        assert len(bad) == 4

    groups = {}
    for extra in (T - 1, T):
        B = sorted(I | {extra})
        H = [J[j][0] for j in B]
        assert read(C, H) is False
        # Verify the disjointness needed by the alternating third difference.
        fixed = {M.triples[rare[h]][2] for h in H}
        assert len(fixed) == len(H)
        for side in (0, 1):
            seen = set()
            for i, j, e in M.triples:
                if e in fixed:
                    a = (i, j)[side]
                    assert a not in seen
                    seen.add(a)
        # Check the two actual witnesses under the 104 or 224 earlier pins.
        W = read(C, [J[j][0] for j in B if j != 10])
        assert W and not score(C, W) and W[abs(J[10][1])] == int(J[10][1] > 0)
        D = C
        for key in H:
            D = force(D, key)
        groups[extra] = {
            j: D[len(C) + 4 * t : len(C) + 4 * t + 4] for t, j in enumerate(B)
        }
        for x in (1, 2):
            w = lift({10: x, 2 * T - 1 - extra: int(x == 2)})
            assert score(D, w | {len(w) + i: 0 for i in range(1, 2 * len(B) + 1)}) == 1
    for j in I:
        (x,) = expected(j, T, r)
        W = lift({j: x})
        for G in groups.values():
            lost(W, G[j])
    W = lift({T - 1: 1, T: 2})
    for extra, G in groups.items():
        lost(W, G[extra])
    print(
        "signed",
        len(C),
        seed,
        J[10],
        "two cores of",
        len(I) + 1,
        "pins",
        4 * (len(I) + 1),
        "pad clauses",
        4 * (M.q - len(I) - 1),
        "unfixed exterior clauses",
        flush=True,
    )


def compress(m, r, j):
    # For the second live alternative, q10=2 and one other change.
    T = r * m + 1
    q = [0] * (2 * T)
    q[10] = 2
    q[T + j] = 1
    table = {(a, a) for a in pairs}
    signature = []
    run = 0
    for i, O in enumerate(ops(T)):
        h = (*O, q[i - T - r - 2], q[i])
        if h == (1, 2, 0, 0, 0):
            run += 1
        else:
            signature.extend([h] if run == 0 else [min(run, 2 + run % 2), h])
            run = 0
        P = step(*h)
        table = {(a, d) for a, b in table for d, _ in P[b]}
    signature.append(min(run, 2 + run % 2))
    assert any(a == b for a, b in table)
    return signature


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions")
    for j in (-1, 0):
        s = compress(3, 26, j)
        for m, r in [(3, 28), (5, 26), (5, 28), (7, 30), (9, 32)]:
            assert compress(m, r, j) == s
        print("second alternative", j, s, flush=True)
    for m, r in [(3, 26), (5, 28)]:
        for seed in (37, 38):
            trial(m, r, seed)
