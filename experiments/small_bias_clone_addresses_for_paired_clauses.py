"""Print deterministic sparse clone tables for complementary pairs of old signed rows."""

from fractions import Fraction
from math import isqrt

from hidden_population_symmetry_and_literal_majority import sparse_clone_print
from large_signed_classes_on_ordinary_gap_and_row_inputs import nae_latin_lift
from thermal_selector_parity_blocks import walsh


def small_bias_steps(bits, rounds):
    """Return h steps and the certified maximal nontrivial character bias, using integer potentials."""
    if bits < 1 or rounds < 1:
        raise ValueError("positive dimension and number of rounds required")
    size = 1 << bits
    rate = isqrt(rounds//(bits+1))
    if rate < 2:
        raise ValueError("need at least 4*(bits+1) rounds")
    # Omit the trivial character from both potentials.
    plus, minus = [0]+[1]*(size-1), [0]+[1]*(size-1)
    steps = []
    for _ in range(rounds):
        scores = walsh([a-b for a, b in zip(plus, minus)])
        step = min(range(size), key=scores.__getitem__)
        steps.append(step)
        for mask in range(1, size):
            sign = 1-2*((mask & step).bit_count() % 2)
            plus[mask] *= rate+sign
            minus[mask] *= rate-sign
    return steps, Fraction(2, rate)


def triple_addresses(bits, steps):
    if bits < 2 or bits % 2:
        raise ValueError("expected an even positive address dimension")
    size = 1 << bits
    even_bits = (size-1)//3
    for step in steps:
        if not 0 <= step < size:
            raise ValueError("step outside address space")
        low, high = step & even_bits, (step >> 1) & even_bits
        rotate = high | ((low ^ high) << 1)
        for center in range(size):
            yield center, center ^ step, center ^ rotate


def paired_gap_print(clauses, bits, rounds):
    """Use the original two-triangle OR gadget, sharing the deterministic table at every site."""
    steps, bound = small_bias_steps(bits, rounds)
    # At one copy the Latin printer is exactly the four signed rows of the original gadget.
    rows = nae_latin_lift(clauses, 1)
    return sparse_clone_print(rows, 1 << bits, triple_addresses(bits, steps)), bound
