"""Finite checks against the literal native clause evaluator."""

from collections import Counter
from fractions import Fraction
from itertools import product
from random import Random

from check_affine_xor_path_evidence import direct_loss
from residual_loss_after_xor_extraction import (
    extract_packets, false_probability, restrict_character, round_loss, walsh_eighths,
)
from signed_pair_summaries_on_affine_sat import clauses_for


def assignment(forms, parameters):
    return {v: ((f & 1) ^ (((f >> 1) & parameters).bit_count() % 2)) for v, f in forms.items()}


def spectral_value(coefficients, parameters):
    return sum(w * (1 - 2 * ((m & parameters).bit_count() % 2)) for m, w in coefficients.items())


def check_scopes():
    rng = Random(6129)
    cases = 0
    for selected in range(1, 256):
        scope = (3, 11, 101)
        rows = []
        for x in range(8):
            if selected >> x & 1:
                row = tuple(-v if x >> j & 1 else v for j, v in enumerate(scope))
                rows.append(row)
                if x % 3 == 0:
                    rows.append(row[::-1])
        rng.shuffle(rows)
        system = extract_packets(rows)
        good = system.coordinates()
        if good is None:
            assert selected == 255
            continue
        dimension, forms = good
        spectrum = walsh_eighths(system.residual, forms)
        assert sum(false_probability(row, forms) for row in system.residual) == Fraction(spectrum.get(0, 0), 8)
        for u in range(1 << dimension):
            word = assignment(forms, u)
            assert all(direct_loss([rows[i]], word) == 0 for i in system.covered)
            assert 8 * direct_loss(rows, word) == spectral_value(spectrum, u)
            cases += 1
        solutions = {tuple(assignment(forms, u).values()) for u in range(1 << dimension)}
        for bits in product(range(2), repeat=3):
            if not direct_loss(rows, dict(zip(scope, bits))):
                assert bits in solutions
        for mask in range(1, 1 << dimension):
            for value in (0, 1):
                restricted, subforms = restrict_character(spectrum, forms, mask, value)
                assert restricted == walsh_eighths(system.residual, subforms)
        word, trace = round_loss(system)
        assert direct_loss(rows, word) == trace[-1] and trace == sorted(trace, reverse=True)
    return cases


def rank_three_equality():
    scopes = [tuple(range(3*i+1, 3*i+4)) for i in range(4)]
    rows = clauses_for(scopes, 0)
    for omitted in range(4):
        other = [i for i in range(4) if i != omitted]
        for j in range(3):
            rows.append(tuple(-scopes[i][j] for i in other))
        rows.append(tuple(-scopes[i][(omitted-i) % 4 - 1] for i in other))
    return rows


def check_equality():
    rows = rank_three_equality()
    assert len(rows) == len(set(rows)) == 32
    assert set(Counter(abs(lit) for r in rows for lit in r).values()) == {8}
    system = extract_packets(rows)
    dimension, forms = system.coordinates()
    assert dimension == 8 and len(system.residual) == 16
    assert all(false_probability(row, forms) == Fraction(1, 8) for row in system.residual)
    values = [direct_loss(rows, assignment(forms, u)) for u in range(1 << dimension)]
    assert Fraction(sum(values), len(values)) == Fraction(len(rows), 16) == 2
    assert sum(v < 2 for v in values) == 139
    spectrum = walsh_eighths(system.residual, forms)
    assert spectrum[1] == -4
    word, trace = round_loss(system)
    assert direct_loss(rows, word) == trace[-1] < 2 and trace[1] <= Fraction(3, 2)
    # The two local equations below imply a contradiction with a third packet.
    controls = clauses_for([(1, 2, 3), (1, 4, 5), (2, 4, 6), (3, 5, 6)], 1)
    assert extract_packets(controls).coordinates() is None
    return len(values), trace


if __name__ == "__main__":
    print(f"{check_scopes():,} affine words on the signed one-scope clause lists, including duplicates")
    words, trace = check_equality()
    print(f"{words} degree-eight words at the exact strict threshold, 139 passes, rounding {trace}")
