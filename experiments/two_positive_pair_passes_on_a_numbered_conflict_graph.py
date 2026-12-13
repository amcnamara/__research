"""Recover missing conflict edges before the anonymous diagonal reader.

Bit 0 of a form is the constant. No pair or block names are supplied.
"""
from collections import defaultdict
from itertools import combinations

from diagonal_columns_and_zero_products_in_one_numbered_layout import read_projection


def consistent(equations):
    # Each packed affine form is set equal to zero.
    basis = {}
    for mask in equations:
        while mask > 1:
            head = mask.bit_length()
            if head not in basis:
                basis[head] = mask
                break
            mask ^= basis[head]
        if mask == 1:
            return False
    return True


def add_conflicts(forms, edges):
    """One simultaneous positive-pair pass including all equal labels."""
    denied = defaultdict(set)
    for i, j in edges:
        denied[forms[i]].add(forms[j])
        denied[forms[j]].add(forms[i])
    # A diagonal pair (i,i) is unnecessary. A repeated form on
    # different labels is allowed, and can even be the constant zero.
    return [(i, j) for i, j in combinations(range(len(forms)), 2)
            if not consistent((forms[i] ^ 1, forms[j] ^ 1, *denied[forms[i]], *denied[forms[j]]))]


def two_passes(forms, edges, marker, stats):
    """Post-layout reader. The graph premise is used only for completeness."""
    first = add_conflicts(forms, edges)
    second = add_conflicts(forms, first)
    return read_projection(forms, second, marker, stats)
