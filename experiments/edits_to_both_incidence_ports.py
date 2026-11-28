"""Checks of the port crossing event and the two homogeneous phase sums."""

from collections import defaultdict
from fractions import Fraction
from itertools import product
from math import prod

from passive_clause_packet_controls import printed_rows, truths
from two_block_raw_spin_search import private_ports


def crossing_check():
    """Try all pairs, allowing the less-changed port array to depend on the pair."""
    words = list(product(range(16), repeat=2))
    crossings = 0
    both_changed = 0
    for before, after in product(words, repeat=2):
        changes = [(u ^ v).bit_count() for u, v in zip(before, after)]
        before_max = max(p.bit_count() for p in before)
        after_min, after_max = sorted(p.bit_count() for p in after)
        for k in range(before_max+1, after_max+1):
            assert after_min <= k-1+min(changes)
            crossings += 1
            both_changed += min(changes) > 0
    assert 0 < both_changed < crossings
    return crossings, both_changed


def literal_phase_sums():
    """Sum the private gates before comparing the two bounds on literal source words."""
    rows = ((1, 2), (2, -1), (2,))
    n = 2
    clauses, owners = private_ports(rows, n)
    ports = len(owners)
    raw_count = 2*(n+ports)
    body_count = 2*len(clauses)
    selectors = 49
    lam = Fraction(1, 16)
    sqrt_lam = Fraction(1, 4)
    failed_at_zero = sum(not any(truths(row, (0,)*n)) for row in rows)

    # Both copies use the same signed body. Tabulate the literal gate sums of one
    # copy, independently of the layer bound derived from old loss and mismatches.
    entries = []
    for word in product((0, 1), repeat=n+ports):
        gate_weights = []
        for phase in (0, 1):
            gate_weights.append(prod(
                sum(lam**printed_rows(phase, gate, truths(row, word)).count(0) for gate in (0, 1))
                for row in clauses
            ))
        entries.append((sum(word[n:]), lam**sum(word)*gate_weights[0], gate_weights[1]))
    mass = defaultdict(lambda: [Fraction(0), Fraction(0)])
    for first, second in product(entries, repeat=2):
        cell = mass[tuple(sorted((first[0], second[0])))]
        cell[0] += first[1]*second[1]
        cell[1] += first[2]*second[2]

    layers = 0
    for b in range(failed_at_zero):
        for k in range(1, failed_at_zero-b+1):
            j = failed_at_zero-b-k+1
            cells = [cell for (small, large), cell in mass.items() if large >= k and small <= k-1+b]
            assert cells
            actual_passive = sum(cell[0] for cell in cells)*(1+lam)**selectors
            actual_active = sum(cell[1] for cell in cells)*2**selectors
            bound_passive = sqrt_lam**k*(1+sqrt_lam)**raw_count*(1+lam)**(selectors+body_count)
            bound_active = 2**(selectors+2*n)*(1+lam)**body_count*(2*lam)**j*(1+2*lam)**(2*ports)
            assert actual_passive <= bound_passive and actual_active <= bound_active
            layers += 1
    return len(entries)**2, layers


def constants():
    v = Fraction(101, 100)*(1+Fraction(1, 6400))
    assert (v*(1+Fraction(1, 2**24))**3)**64 < 2
    assert Fraction(41, 10)**28 < 2**57
    assert Fraction(21504, 144)-57 > 92
    assert Fraction(21504, 8192)-Fraction(28, 64) > 2
    assert Fraction(21503*7, 4096)-Fraction(65*28, 64)-6 > 2
    for m in range(1, 8193):
        failures = (m+7)//8
        for divisor, b, scale, passive_needed, active_needed in (
            (144, m//9, 144, 1, 1),
            (4096, failures-(m+511)//512, 4096, 1, 7),
        ):
            k = (m+divisor-1)//divisor
            assert k <= (failures+1)//2
            assert k*scale >= passive_needed*m
            assert (failures-b-k+1)*scale >= active_needed*m
        assert (63*m)//512 <= failures-(m+511)//512


if __name__ == "__main__":
    constants()
    crossings, both = crossing_check()
    words, layers = literal_phase_sums()
    print(f"Verified {crossings:,} boundary crossings, including {both:,} with both arrays edited.")
    print(f"Summed {words:,} doubled raw words on {layers} layers and checked 8,192 pairs of radius bounds.")
