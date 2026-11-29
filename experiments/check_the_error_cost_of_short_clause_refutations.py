"""Check perturbations of central moments and count dilution on full printed incidences."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
from random import Random

from check_magic_square_rows_in_the_folded_pivot_test import small_square, square_contexts
from decoding_old_witnesses_from_short_odd_outer_lists import clauses_by_component
from expanding_the_clause_walk_by_rewiring_unused_helpers import split_occurrences_on_expander


def perturbed_words():
    rng = Random(450619)
    tested = changed = nonvacuous = 0
    for n in (16, 255, 65536):
        denom = 2 * (n*n + 1)
        zz, xx = n*n - 1, 2*n
        axes = [(n*n + 1, 0), (zz, xx), (zz, -xx)]
        projectors = {(i, a): (n*n+1+a*z, a*x, a*x, n*n+1-a*z)
                      for i, (z, x) in enumerate(axes) for a in (-1, 1)}
        # A GHZ state has equal Z spins on each pair. Its one-qubit marginal is I/2.
        energy = 3 * sum((1-F(z*z, (n*n+1)**2))/2 for z, _ in axes)

        def moment(word):
            a, b, c, d = 1, 0, 0, 1
            for label in word:
                e, f, g, h = projectors[label]
                a, b, c, d = a*e+b*g, a*f+b*h, c*e+d*g, c*f+d*h
            return F(a+d, 2 * denom**len(word))

        for level in (2, 3, 4):
            for _ in range(100):
                word = rng.choices(list(projectors), k=2*level)
                center = word.copy()
                center[level-1], center[level] = center[level], center[level-1]
                left = moment(word)
                difference = abs(left - moment(center))
                assert difference**2 <= (4*level)**2 * energy
                assert (left - moment(sorted(word)))**2 <= (8*level**3)**2 * energy
                changed += difference != 0
                nonvacuous += difference != 0 and (4*level)**2 * energy < F(1, 100)
                tested += 1
    assert changed and nonvacuous
    return tested, changed, nonvacuous


def printed_squares(copies, contradictory):
    square = small_square(square_contexts()).rows
    raw = []
    for j in range(copies):
        for i, row in enumerate(square):
            # Toggling one coordinate of the four exclusions makes the last parity even.
            adjusted = tuple(-v if j >= contradictory and i >= 20 and col == 0 else v
                             for col, v in enumerate(row))
            raw.append(tuple((1 if v > 0 else -1)*(abs(v)+9*j) for v in adjusted))
    rows, groups = split_occurrences_on_expander(raw)
    return raw, rows, groups


def dilution_controls():
    cases = incidences = 0
    for copies in (1, 2, 5, 16):
        for contradictory in sorted({0, 1, copies//2, copies}):
            raw, rows, _ = printed_squares(copies, contradictory)
            assert len(rows) == 240*copies and len(tuple(clauses_by_component(rows))) == 1
            ports = defaultdict(list)
            bad = 0
            for row in rows:
                needs_one = all(v > 0 for v in row)
                values = [int(needs_one and i == 0) for i in range(3)]
                assert any(bit == (v > 0) for bit, v in zip(values, row))
                for v, b in zip(row, values):
                    ports[abs(v)].append(b)
                bad += needs_one
            assert bad == contradictory and set(map(len, ports.values())) == {5}
            mismatch = sum(x != y for answers in ports.values() for x, y in product(answers, repeat=2))
            p = F(mismatch, 25*len(ports))
            assert p == F(8*contradictory, 15*len(rows))
            assert 1-(1-p)**3 <= F(8*contradictory, 5*len(rows))
            # A pair of overlapping row supports (fractional weights 1/2) has load <=1.
            supports = [set(range(24*j, 24*(j+1))) for j in range(copies)]
            supports = [s | supports[(j+1) % copies] for j, s in enumerate(supports)]
            load = Counter(r for support in supports for r in support)
            assert max(load.values()) <= 2
            incidences += 25*len(ports)
            cases += 1
    return cases, incidences


if __name__ == "__main__":
    print("Perturbed full moments, changed central interchanges and small-error tests", perturbed_words())
    print("Literal dilution cases and checked endpoint draws", dilution_controls())
