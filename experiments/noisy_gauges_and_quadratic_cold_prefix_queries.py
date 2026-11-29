"""Matched noisy-prefix trials and exact finite quadratic-sign calculations."""

from fractions import Fraction

from cold_parity_prefixes_on_hidden_signed_ladders import online_cold_trial
from optimal_source_words_from_regular_leaf_pairs import fwht
from synthesizing_pauli_clause_updates import parity
from whole_component_pivot_laws import binary_rank


def noisy_trial(rows, target, variables, rng, unsigned_bit, flip=Fraction(1, 1025)):
    """Expose the noisy gauged past, give the unsigned mark, and score its clean gauged bit."""
    flip = Fraction(flip)
    if not 0 < flip < Fraction(1, 2):
        raise ValueError("the binary flip probability must be between zero and one half")
    gauge = rng.getrandbits(variables)
    def observe(records, mark):
        noisy = tuple((row, sign ^ parity(row & gauge) ^ (rng.randrange(flip.denominator) < flip.numerator))
                      for row, sign in records)
        bit = unsigned_bit(noisy, mark)
        if bit not in (0, 1):
            raise ValueError("the predictor returns a Boolean parity")
        return bit ^ parity(mark & gauge)
    return online_cold_trial(rows, target, variables, rng, observe)


def quadratic_sign(polar, linear, word):
    bit = parity(linear & word)
    for j, row in enumerate(polar):
        if word >> j & 1:
            bit ^= parity(row & word & ((1 << j)-1))
    return 1-2*bit


def principal_rank(matrix, selected):
    return binary_rank([row & selected for j, row in enumerate(matrix) if selected >> j & 1])


def noisy_expectations(polar, linear, flip):
    """Apply independent label noise to every shifted copy of the quadratic sign."""
    size = 1 << len(polar)
    walsh = fwht([quadratic_sign(polar, linear, x) for x in range(size)])
    rho = 1-2*flip
    blurred = fwht([coefficient*rho**s.bit_count() for s, coefficient in enumerate(walsh)])
    return walsh, [a/size for a in blurred]
