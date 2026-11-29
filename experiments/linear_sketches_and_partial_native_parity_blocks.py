"""Affine laws for selected physical blocks, with an arbitrary supplied binary syndrome."""

from fractions import Fraction
from math import comb

from check_sat_loss_at_five_row_junctions import print_native
from zero_loss_moments_on_the_printed_five_row_source import lift_word


def set_bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length()-1
        mask ^= bit


def selected_block_layout(clauses, homes, decorated):
    """For each site give (block group, raw mask, anchor coefficient, sign) when selected."""
    n = max(abs(lit) for clause in clauses for lit in clause)
    _, count, blocks = print_native(clauses, decorated)
    base = lift_word(clauses, 0, decorated, 0, True)
    anchor_change = lift_word(clauses, 0, decorated, 1, True) ^ base
    raw_changes = [lift_word(clauses, 1 << i, decorated, 0, True) ^ base for i in range(n)]
    owners = [None]*(n+1)+[home for home in homes for _ in range(13 if decorated else 10)]
    assert len(owners) == count
    signals = [(home, sum(1 << i for i, column in enumerate(raw_changes) if column >> j & 1),
                anchor_change >> j & 1, 1-2*(base >> j & 1)) for j, home in enumerate(owners)]
    assert all(mask.bit_count() <= 1 for _, mask, _, _ in signals)
    return n, signals, blocks


def block_equations(group, rows, signs, signals, anchor):
    masks = [rows[group]]
    phases = [signs[group]]
    for j, (home, raw_mask, uses_anchor, sign) in enumerate(signals):
        if home == group:
            masks.append((1 << j) ^ raw_mask ^ (uses_anchor << anchor))
            phases.append(sign)
    return masks, phases


def partial_character(mask, signals, representations, limit):
    needed, raw, anchor, phase = set(), 0, 0, 1
    for j in set_bits(mask):
        home, raw_mask, use_anchor, sign = signals[j]
        if home is not None:
            needed.add(home)
        raw ^= raw_mask
        anchor ^= use_anchor
        phase *= sign
    realization = representations.get(raw)
    if anchor or realization is None:
        return None
    family, sign = realization
    needed.update(family)
    return None if len(needed) > limit else (frozenset(needed), phase*sign)


def averaged_character(term, level, total, excluded=None):
    if term is None:
        return Fraction()
    groups, sign = term
    if excluded in groups or len(groups) > level:
        return Fraction()
    denom = comb(total-(excluded is not None), len(groups))
    return sign*Fraction(comb(level, len(groups)), denom)


def character_basis(masks, rhs):
    """Gaussian basis with XOR labels, including symbolic sketch right-hand sides."""
    pivots = {}
    for mask, label in zip(masks, rhs):
        while mask:
            top = mask.bit_length()-1
            if top not in pivots:
                pivots[top] = mask, label
                break
            other, offset = pivots[top]
            mask ^= other
            label ^= offset
        else:
            raise ValueError("affine rows must be independent")
    return pivots


def implied_character(mask, pivots):
    label = 0
    while mask:
        row = pivots.get(mask.bit_length()-1)
        if row is None:
            return None
        other, offset = row
        mask ^= other
        label ^= offset
    return label


def repeated_simplex(length, dimension):
    return [sum(1 << j for j in range(length) if (1+j % ((1 << dimension)-1)) >> i & 1)
            for i in range(dimension)]
