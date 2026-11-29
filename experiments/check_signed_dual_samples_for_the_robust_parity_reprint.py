"""Compare signed dual samples with literal primal sums, gate ranks and occurrence counts."""

from collections import Counter
from fractions import Fraction
from functools import reduce
from itertools import product
from math import comb
from operator import xor

from affine_matching_lists_in_one_native_print import reduce_pair
from affine_product_side_search import solve_rows
from boolean_gates_in_four_lift_matchings import EVEN
from check_random_row_on_the_robust_parity_reprint import literal_corner, old_formula, old_loss
from native_reprint_of_robust_matching_losses import native_parity_weights, raw_parity_rows
from robust_matching_repairs_on_four_row_lifts import RobustMatchingLift
from signed_dual_samples_for_the_robust_parity_reprint import (
    quartet_value, signed_pair, subsets, support_bases, support_probability, wire_neighbors,
)


def miniature():
    # Two coincident quartets give eight representatives, including exact zero samples.
    rows = [sum(1 << (2*j + (a >> j & 1)) for j in range(3)) for a in EVEN]
    temperatures = [Fraction(1, 5)]
    for decorated in (False, True):
        good, bad = native_parity_weights(decorated)
        temperatures.append(bad/good)
    comparisons = zero_draws = 0
    for charges in ((1, 0), (1, 2), (7, 1), (1, 6)):
        words = Counter()
        for word in range(64):
            value = sum(((row & word).bit_count() % 2) << i for i, row in enumerate(rows))
            words[sum((charge ^ value).bit_count() for charge in charges)] += 1
        for rho in temperatures:
            theta = (1-rho)/(1+rho)
            den = num = 0
            for first, second in product(range(8), repeat=2):
                if reduce(xor, (r for i, r in enumerate(rows) if (first ^ second) >> i & 1), 0):
                    continue
                # The omitted fourth indicator is fixed to zero in this quotient section.
                values = [quartet_value(v, c, theta) for v, c in zip((first, second), charges)]
                for v, c, actual in zip((first, second), charges, values):
                    assert actual == quartet_value(15 ^ v, c, theta)
                weight, score = signed_pair((first, second), charges, rho)
                killed = any(c.bit_count() % 2 and v.bit_count() == 2
                             for v, c in zip((first, second), charges))
                assert (weight == 0) == bool(killed)
                if killed:
                    assert score == 0
                    zero_draws += 1
                den += weight
                num += score
                comparisons += 1
            primal = sum(n * rho**h for h, n in words.items())
            assert den * ((1+rho)/2)**8 == primal / 64
            assert num / den == sum(n*h * rho**h for h, n in words.items()) / (8*primal)
    return comparisons, zero_draws


def absolute_proposal():
    # Distinct even corner patterns on a common quartet give unavoidable excess two.
    rho = Fraction(1, 64)
    charges = (1, 6)
    pairs = [signed_pair((v, v), charges, rho) for v in range(8)]
    reference = [signed_pair((v, v), (7, 6), rho)[0] for v in range(8)]
    assert [abs(d) for d, _ in pairs] == list(map(abs, reference))
    norm = sum(abs(d) for d, _ in pairs)
    den = sum(d for d, _ in pairs)
    mean = sum(n for _, n in pairs) / den
    baseline = Fraction(1, 8)
    assert mean >= Fraction(3, 8) and den/norm < 8*rho**2
    law = Counter()
    for weight, num in pairs:
        if weight:
            sign = 1 if weight > 0 else -1
            score = num/weight
            assert abs(score-baseline) <= 4*rho**2
            law[sign, sign*(score-baseline)] += abs(weight)/norm
    assert sum(law.values()) == 1
    distribution = {(0, 0): Fraction(1)}
    trials = []
    for size in range(1, 11):
        updated = Counter()
        for (w, y), mass in distribution.items():
            for (sign, value), chance in law.items():
                updated[w+sign, y+value] += mass*chance
        distribution = updated
        failed = sum(mass for (w, y), mass in distribution.items()
                     if w and abs((baseline+y/w)-mean) > Fraction(1, 1<<22))
        assert failed > Fraction(12, 25)
        trials.append(size)
    for t in range(1, 513):
        distant = sum(comb(t, j) for j in range(t+1) if 16*(2*j-t)**2 >= t)
        assert 2*distant >= 1 << t
    for decorated in (False, True):
        good, bad = native_parity_weights(decorated)
        r = bad/good
        for charge, mask in product(range(16), range(16)):
            d, n = signed_pair((mask,), (charge,), r)
            if d:
                assert abs(n/d - Fraction(charge.bit_count() % 2, 4)) <= 4*r*r
        assert 32*4*r*r + Fraction(4, 1<<30) < Fraction(1, 1<<26)
    return len(trials), 512, 512


def projected_crossings(lift, local=None):
    """Project the literal binary dual, quotienting by each quartet complement."""
    pivots, odd = {}, []
    for index, (sites, _) in enumerate(raw_parity_rows(lift)):
        group, address = divmod(index, 4)
        if local is not None and not 124*local <= group < 124*(local+1):
            if group >= 124*(local+1):
                break
            continue
        if address == 3:
            continue
        row = sum(1 << (v-1) for v in sites)
        if group in lift.crossings:
            odd.append(row)
        else:
            residual, _ = reduce_pair(row, 0, pivots)
            if residual:
                pivots[residual.bit_length()-1] = residual, 0
    clean_rank = len(pivots)
    directions = []
    for i, row in enumerate(odd):
        residual, tag = reduce_pair(row, 1 << i, pivots)
        if residual:
            pivots[residual.bit_length()-1] = residual, tag
        else:
            directions.append(tag)
    return directions, clean_rank, len(pivots)


def gate_data(word):
    """Read four literal masks in an isolated gate and its six endpoint discrepancies."""
    parities, discrepancy = [], 0
    for g, (i, j) in enumerate(product(range(2), repeat=2)):
        mask = (word >> (3*g)) & 7
        parities.append(mask.bit_count() % 2)
        address = reduce(xor, (t for k, t in enumerate(EVEN) if mask >> k & 1), 0)
        for port, module in enumerate((i, 2+j, 4+(i ^ j))):
            discrepancy ^= ((address >> port) & 1) << module
    assert len(set(parities)) == 1 and discrepancy.bit_count() % 2 == 0
    alive = all(((word >> (3*g)) & 7).bit_count() != 2 for g in range(4))
    return parities[0], discrepancy, alive


def linear_support(basis, gates):
    # Fix the entire three-bit section to zero on each even-mask gate.
    # Each remaining gate needs only odd parity at its first crossing.
    total = Fraction()
    for even in subsets(range(gates)):
        equations = []
        for g in range(gates):
            masks = [1 << (12*g+i) for i in range(12)] if g in even else [7 << (12*g)]
            for mask in masks:
                row = sum(((v & mask).bit_count() % 2) << i for i, v in enumerate(basis))
                equations.append((row, int(g not in even)))
        solution = solve_rows(equations, len(basis))
        if solution is not None:
            free = sum(bool(v) for v in solution[1])
            total += Fraction(1, 1 << (len(basis)-free))
    return total


def literal_gates():
    layout_count = local_words = projected_words = native_rows = 0
    for positive in range(4):
        clause = tuple(i+1 if i < positive else -i-1 for i in range(3))
        lift = RobustMatchingLift([clause], 13)
        gates = len(lift.gates)
        for g in range(gates):
            basis, clean, full = projected_crossings(lift, g)
            assert (len(basis), clean, full) == (4, 162, 170)
            hist = Counter(gate_data(reduce(xor, chosen, 0)) for chosen in subsets(basis))
            assert hist == {(0, 0, True): 1, (0, 0, False): 7, (1, 0, True): 8}
            local_words += sum(hist.values())
        basis, _, _ = projected_crossings(lift)
        assert len(basis) == 9*gates-len(wire_neighbors(lift.gates))
        probability = support_probability(lift.gates)
        assert linear_support(basis, gates) == probability == sum(support_bases(lift))
        assert Fraction(1, 2)**gates <= probability <= Fraction(33, 64)**gates
        if positive == 0:
            counts = Counter()
            for chosen in subsets(basis):
                word = reduce(xor, chosen, 0)
                data = [gate_data(word >> (12*g)) for g in range(gates)]
                counts[tuple(d for _, d, _ in data), all(alive for _, _, alive in data)] += 1
            dwords = {d for d, _ in counts}
            for d in dwords:
                total = counts[d, True] + counts[d, False]
                assert total == 16**gates
                assert Fraction(counts[d, True], total) == Fraction(1, 2)**gates * Fraction(9, 8)**d.count(0)
            projected_words += sum(counts.values())
        native_rows += 4*len(lift.base)
        layout_count += 1
    return layout_count, local_words, projected_words, native_rows


def matched(repeats):
    records = []
    leading = []
    for yes in (False, True):
        old = old_formula(yes)
        lift = RobustMatchingLift(old * repeats, 13)
        s = 4*len(lift.base)
        m, gates = len(lift.clauses), len(lift.gates)
        assert (m, gates) == (16*repeats, 56*repeats)
        assert min(old_loss(old, x) for x in range(16)) * repeats == (0 if yes else 2*repeats)
        assert Fraction(m, 96*s) > Fraction(1, 1 << 22)
        # Both promised means lie strictly on opposite sides of a common threshold.
        threshold = Fraction(4*gates, s) + Fraction(17*m, 96*s)
        assert Fraction(4*gates, s) + Fraction(m, 6*s) + Fraction(1, 1<<22) < threshold
        assert Fraction(4*gates, s) + Fraction(3*m, 16*s) - Fraction(1, 1<<22) > threshold
        assert 242*Fraction(m, 4) - 8*gates - Fraction(14*(s//4), 1<<20) > 32*m
        hist = Counter(rhs.bit_count() for _, rhs in lift.base)
        records.append((s, lift.fibers, tuple(sorted(hist.items())), Counter(map(literal_corner, old))))
        base = support_bases(lift if repeats == 1 else RobustMatchingLift(old, 13))
        assert base[0] > max(base[1:])
        survival = sum(b**repeats for b in base)
        assert Fraction(1, 2)**gates <= survival <= Fraction(33, 64)**gates
        assert Fraction(501958568095, 10**12)**56 < base[0] < Fraction(501958568105, 10**12)**56
        leading.append(base[0])
    assert records[0] == records[1] and leading[0] == leading[1]
    return m, gates, records[0][0]


if __name__ == "__main__":
    print("Shared signed values versus exact primal sums (including killed draws):", miniature())
    print("Absolute-law ratio sizes, fair-sign tails and cold local scores:", absolute_proposal())
    print("Literal (layouts, isolated projections, full projected words, signed rows):", literal_gates())
    print("Matched (old clauses, gates, signed rows):", [matched(k) for k in (1, 2, 4)])
