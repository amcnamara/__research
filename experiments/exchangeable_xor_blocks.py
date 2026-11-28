"""Exact packet-exchange and causal-history checks for repeated physical XOR outputs."""

from fractions import Fraction
from itertools import product
from math import prod

from clamped_raw_word_gap import gate_violations
from sampler_local_views import mgg_edges


BITS = (0, 1)
PARENTS = tuple(product(BITS, repeat=2))
PAIRS = PARENTS


def slot_weight(selectors, output, parents, penalty):
    """Sum the four compiled gates; leave the pin and clause selectors clamped."""
    a, b = penalty.numerator, penalty.denominator
    weight = a if output and not selectors[0] else b
    for selector, (x, y) in zip(selectors[1:], PARENTS):
        forbidden = (1 ^ x ^ y, x, y)
        literals = tuple(int(v != f) for v, f in zip((output, *parents), forbidden))
        local = 0
        for gate in BITS:
            losses = gate_violations(selector, literals, gate)
            local += a**losses * b**(2-losses)
        weight *= local
    return weight


def sum_swaps():
    # Ten free MGG selectors carry two pins and eight output-first clauses.
    # Rewards are summed, and the six outside selectors are conditioned.
    grid = mgg_edges(4)
    ratios = (Fraction(3, 4), Fraction(1), Fraction(3, 2))
    controls = 0
    role_terms = 0
    for penalty in (Fraction(1, 16), Fraction(2, 5)):
        a, b = penalty.numerator, penalty.denominator
        for parents in PARENTS:
            weights = {(selectors, z): slot_weight(selectors, z, parents, penalty)
                       for selectors in product(BITS, repeat=5) for z in BITS}
            for boundary in (0, 0b101001, 0b111111):
                outside = tuple((boundary >> i) & 1 for i in range(6))
                inactive = 0
                totals = dict.fromkeys(ratios, 0)
                base = dict.fromkeys(PAIRS, 0)
                for local in product(BITS, repeat=10):
                    tau = local + outside
                    cuts = sum(tau[i] != tau[j] for i, j in grid)
                    exterior = a**cuts * b**(len(grid)-cuts)
                    exterior *= prod(b + (b if s else a) for s in tau)
                    slots = (local[:5], local[5:])
                    for left_slot in BITS:
                        left, right = slots[left_slot], slots[1-left_slot]
                        for z, w in PAIRS:
                            ordinary = exterior * weights[left, z] * weights[right, w]
                            base[z, w] += ordinary
                            if (z, w) == (0, 1):
                                inactive += ordinary * (1-right[0])
                            if (z, w) == (1, 0):
                                for ratio in ratios:
                                    totals[ratio] += ordinary * (ratio if not left[0] else 1)
                            role_terms += 1
                assert base[0, 1] == base[1, 0] and 0 < inactive < base[0, 1]
                assert all(weight > 0 for weight in base.values())
                for ratio in ratios:
                    assert totals[ratio] == base[0, 1] + (ratio-1)*inactive
                    controls += 1
    return role_terms, controls


def score(word):
    return word[0]-word[1]


def causal_histories():
    # Each released block has three copies. Its histogram probabilities can
    # use every earlier ordered position. Enumerate both scores' exact MGFs.
    words = tuple(product(BITS, repeat=3))
    histories = {(): Fraction(1)}
    checks = 0
    for length in range(4):
        extended = {}
        for past, mass in histories.items():
            index = sum((j+1)*(3*w[0]+2*w[1]+w[2]) for j, w in enumerate(past))
            weights = {w: 1+(index+2*sum(w)+length)**2 % 11 for w in words}
            kernel = {w: Fraction(v, sum(weights.values())) for w, v in weights.items()}
            assert sum(p*score(w) for w, p in kernel.items()) == 0
            for sign in (-1, 1):
                assert sum(p*Fraction(2)**(sign*score(w)) for w, p in kernel.items()) <= Fraction(5, 4)
            for w, p in kernel.items():
                extended[past+(w,)] = mass*p
            checks += 1
        histories = extended
        assert sum(histories.values()) == 1
        for sign in (-1, 1):
            mgf = sum(p*Fraction(2)**(sign*sum(map(score, h))) for h, p in histories.items())
            assert mgf <= Fraction(5, 4)**(length+1)
    return checks, len(histories)


def future_reveals_orientation():
    # First block is uniform on the 24 one-hot words. A symmetric next
    # block can disclose exactly which sign the previous pair had.
    masses = {}
    for index in range(24):
        first = tuple(int(i == index) for i in range(24))
        next_count = {-1: 0, 0: 12, 1: 24}[score(first)]
        masses[score(first), next_count] = masses.get((score(first), next_count), 0) + Fraction(1, 24)
    assert sum(s*p for (s, _), p in masses.items()) == 0
    assert masses[1, 24] == sum(p for (_, count), p in masses.items() if count == 24) == Fraction(1, 24)
    assert masses[-1, 0] == sum(p for (_, count), p in masses.items() if count == 0) == Fraction(1, 24)
    return len(masses)


if __name__ == "__main__":
    terms, odds = sum_swaps()
    prefixes, leaves = causal_histories()
    print(f"Checked {terms:,} ordered packet weights and {odds} marked odds after summing selectors.")
    print(f"Checked both signed exponential bounds at {prefixes} adaptive prefixes and {leaves:,} leaves.")
    print(f"Later symmetric histograms identify all {future_reveals_orientation()} possible earlier scores.")
