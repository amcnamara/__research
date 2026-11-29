"""Recover exact coupled word prices, the two soundness margins and actual hidden native scores."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import permutations, product
from random import Random

from check_a_public_pauli_table_on_the_full_folded_sat_gap import actual_atoms, check_native_tables
from check_qubit_thresholds_for_classical_sat_rounding import hidden_scores
from check_tensor_products_of_small_pauli_line_tests import packed
from coupled_two_qubit_tables_for_strict_pauli_lines import (
    PAIR_BIAS, coupled_bit, layer_tables, pair_bit, round_strict_lines,
)
from exact_exterior_sign_balance_on_the_complete_pivot_reduction import (
    COST_TILT, COUNT_TILT, DEGREE, PRE_JOIN_FRACTION, fair_loss_mass, joint_terms, log_bounds,
)
from inferring_pauli_operators_from_signed_clause_parities import full_literal_parities, verify
from pauli_pair_scores_on_balanced_stars import even_score_coefficients
from public_pauli_labels_on_folded_sat_stars import FoldedStarPrint
from rounding_named_pauli_clause_measurements import lines, multiply, ordinary_loss


def point_histogram():
    tests = [(a, b, q, (-1)**h) for x, y, z, h in lines(2) for a, b, q in permutations((x, y, z))]
    signed = Counter()
    lone = Counter()
    for a, b, q, sign in tests:
        lone[q] += sign
        for x, y, z, s in tests:
            signed[q, z] += sign*s*(-1)**(pair_bit(a, x) ^ pair_bit(b, y) ^ pair_bit(q, z))
    assert Counter(lone.values()) == {6: 6, 2: 9}
    hist = Counter(signed.values())
    assert hist == {4: 6, 8: 12, 12: 36, 16: 72, 20: 51, 24: 12, 28: 18, 32: 12, 36: 6}
    assert F(sum(signed.values()), 8100) == PAIR_BIAS
    assert F(sum(t*t for t in signed.values()), 225*36**2) == F(199, 675)
    coeff = even_score_coefficients(15)
    pair_moments = [sum(F(k, 36)**(2*j)*v for k, v in hist.items())/225 for j in range(len(coeff))]
    single = [sum(F(k, 6)**(2*j) for k in lone.values())/15 for j in range(len(coeff))]
    prices = {r: sum(c*p**(r//2)*q**(r%2) for c, p, q in zip(coeff, pair_moments, single))
              for r in range(1, 15)}
    assert all((v < F(3, 32)) == (r <= 11) for r, v in prices.items())
    assert prices[11] < F(3, 32)-F(55, 10**7) and prices[12] > F(3, 32)+F(52, 10**6)
    return len(tests)**2, sorted(hist.items()), [float(prices[k]) for k in (8, 9, 10, 11, 12)]


def soundness_margins():
    rho = F(181, 200)
    mean = sum(k*p/30 for k, p in enumerate(fair_loss_mass(15)))
    tilted = sum(w for w, _, _ in joint_terms(COST_TILT, COUNT_TILT))
    complete = mean-F(15548, 100000)*rho**70-F(1, 2**54)
    rate = (30*PRE_JOIN_FRACTION*log_bounds(COST_TILT)[0]
            - log_bounds(tilted+F(23235, 10**6)*rho**224+COUNT_TILT**30/F(2**53))[1]
            - 60*log_bounds(F(2))[1]/DEGREE)
    assert complete > F(3, 32)+F(104, 10**7) and rate > F(41, 10**14)
    return float(complete), float(rate)


def folded_samples():
    random = Random(91143)
    old_banks = defaultdict(list)
    for _, name, side, x, y, bit, _ in actual_atoms():
        old_banks[name, side].append((x, y, bit))
    axis_choices = defaultdict(list)
    for x, y, z, _ in lines(2):
        for a, _, q in permutations((x, y, z)):
            axis_choices[q].append(a)
    result = []
    for r, count in ((3, 12), (4, 20), (11, 48), (280, 2), (896, 2)):
        k = 2*r
        printer = FoldedStarPrint(k)
        old = {v: (v-1) & 1 for group in old_banks.values() for x, y, _ in group for v in (x, y)}
        tuples = {}
        pivots = []
        for i in range(count):
            pivot = [random.randrange(1, 16) for _ in range(r)]
            q = packed(pivot, 2)
            tuples[q] = pivot
            p = 10000+i%3
            old[p] = 1
            rows = []
            indices = random.sample(range(75), 60)
            for j in range(30):
                side = int(j >= 15)
                x, y, bit = random.choice(old_banks[i%3, side])
                flip = random.randrange(2)
                x *= (-1)**flip
                y *= (-1)**(flip ^ bit)
                if random.randrange(2):
                    x, y = y, x
                left = [random.choice(axis_choices[v]) for v in pivot]
                a = packed(left, 2)
                tuples[a] = left
                tuples[a ^ q] = [v ^ w for v, w in zip(left, pivot)]
                assert multiply(a, a ^ q, k) % 4 == sum(multiply(v, v ^ w, 2) for v, w in zip(left, pivot)) % 4
                rows.append((side, x, y, indices[2*j:2*j+2], a, random.randrange(2)))
            pivots.append(len(printer.operators)+1)
            printer.star(p, q, random.randrange(2), rows)
        out = printer.clauses
        assert verify(out, full_literal_parities(out), k, printer.operators)
        assert ordinary_loss(out, printer.lift_word(old)) == 0
        if r <= 4:
            table = {v: (tuples[a], s) for v, (a, s) in printer.operators.items()}
            word, price = round_strict_lines(out, table)
            assert ordinary_loss(out, word) <= price < F(3, 32)*len(out)
        else:
            word = {v: s ^ coupled_bit(tuples[a]) for v, (a, s) in printer.operators.items()}
            for i, p in enumerate(pivots):
                block = out[30*i:30*(i+1)]
                assert all(abs(t[0]) == p for t in block)
                word[p] = min((0, 1), key=lambda b: sum((b == (z < 0) and word[abs(x)] == (x < 0)
                                                         and word[abs(y)] == (y < 0)) for z, x, y in block))
        hidden = hidden_scores(out, word, 3513+r)
        masks = check_native_tables(out, printer.operators, k) if r >= 280 else []
        result.append((r, len(out), hidden, masks))
    return result


if __name__ == "__main__":
    print("Coupled products, point sums and five exact-rational prices as decimals", point_histogram())
    print("Deterministic NO price and signed regular rate", soundness_margins())
    print("Factors, sampled folded rows, both native scores and high-width masks", folded_samples())
