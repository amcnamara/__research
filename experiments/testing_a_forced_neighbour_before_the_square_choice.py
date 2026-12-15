"""Use all slope-forced neighbours. A remaining compatible request can still be missed."""

from random import Random

import finding_a_cover_by_one_ternary_equation_per_square as f
from check_unconditioned_three_occurrence_native_sources import transformed
from checking_the_signed_ternary_square_witness import grid
from rainbow_matchings_in_the_compact_sat_source import RainbowSource, printed_rows


def check(M, literal):
    index = {}
    for i, (s, (b, m)) in enumerate(zip(M.source.cores, M.local)):
        index[s.sites[b.bit_length() - 1] * (-1 if m & b else 1)] = i
    T = M.triples
    j = index[literal]
    sides, E = f.identify(T, parallel=True)
    d = f.slope(sides, E, j)
    if d is False:
        return False
    for scope, a in enumerate(T[j][:2]):
        for k, t in enumerate(T):
            if k == j or t[scope] != a:
                continue
            table = E[t[2]][2]
            if all(f.slope(sides, E, u) is False for u in table.values() if u != k):
                return False
    return None


def extension(C, literal):
    if check(RainbowSource(C), literal) is False:
        return False
    return f.read(C, literal)


def evidence():
    for seed in (37, 38):
        T = grid(3)
        C, K = transformed(printed_rows(54, T), Random(seed))
        M = RainbowSource(C)
        rejected = [i for i in range(162) if check(M, K[3 * i + 1]) is False]
        assert rejected == [4, 5, 12, 15, 27, 33]
        assert extension(C, K[37]) is False and extension(C, K[1])
        print("forced neighbour", seed, K[37], rejected)
        T = grid(4)
        C, K = transformed(printed_rows(96, T), Random(seed))
        assert extension(C, K[4]) is None
        # Independently construct a true hit on the same request. The extra
        # indices are used only by this verifier, not by either reader.
        sides, E = f.identify(T)
        data = f.squares(sides, E)
        rows = list(f.port_rows(E, data))
        base, lines = f.equations(rows)
        sol = f.solution(
            base
            + [lines[2 * i + int(i in (13, 14))] for i in range(16)]
            + [f.plus(f.L(1), f.L(0, -1))]
        )
        J = f.lift(E, data, rows, sol)
        M = RainbowSource(C)
        rare = {
            s.sites[b.bit_length() - 1] * (-1 if m & b else 1): i
            for i, (s, (b, m)) in enumerate(zip(M.source.cores, M.local))
        }
        W = M.old_word({rare[K[3 * i + 1]] for i in J}, pay=False)
        assert W[abs(K[4])] == int(K[4] > 0)
        assert all(any(W[abs(x)] == int(x > 0) for x in row) for row in C)
        print("outside but feasible", seed, K[4], len(C))


if __name__ == "__main__":
    evidence()
