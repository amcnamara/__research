"""Recognize independent Fano row blocks from received masks and sample their labelled law."""

from collections import defaultdict
from itertools import chain

from overlapping_matching_error_patches import dependencies


def fano_chart(records):
    """Return affine rows on three fair bits per recovered independent block.

    Each distinct input mask must occur with as many positive as negative labels.
    This makes the occurrence-weighted energy constant at any common temperature.
    """
    records = tuple(records)
    counts = defaultdict(lambda: [0, 0])
    for row, sign in records:
        if row <= 0 or sign not in (0,1):
            raise ValueError("expected a nonzero binary mask and a binary sign")
        counts[row][sign] += 1
    if any(a != b for a, b in counts.values()):
        raise ValueError("the two sign multiplicities must agree on every received mask")
    remaining = set(counts)
    basis = []
    expression = {}
    while remaining:
        first = min(remaining)
        block = {first} | {other for other in remaining if (first ^ other) in remaining}
        if len(block) != 7:
            raise ValueError("a simple block must contain seven nonzero directions")
        second = min(block-{first})
        third = min(block-{first, second, first^second})
        local = (first, second, third)
        values = [0]
        for row in local:
            values += [x ^ row for x in values]
        if set(values[1:]) != block:
            raise ValueError("the observed block is not the three-dimensional binary punctured cube")
        expression.update((mask, j << len(basis)) for j, mask in enumerate(values) if j)
        basis.extend(local)
        remaining.difference_update(block)
    if dependencies(basis):
        raise ValueError("the recovered block bases are not mutually independent")
    chart = tuple((expression[mask],sign) for mask,sign in records)
    return tuple(basis), chart


def draw_fano_rows(basis, chart, rng):
    """Sample each row error from the recovered three-bit expression and its actual sign."""
    seed = rng.getrandbits(len(basis))
    return tuple(((scope & seed).bit_count() % 2) ^ sign for scope,sign in chart)


def joined_scopes(length):
    """Seven 60-site scopes per cell, with one old site shared at each connection."""
    if length < 1:
        raise ValueError("expected a positive number of cells")
    result = []
    for cell in range(length):
        groups = [tuple(range(104*cell + 15*j, 104*cell + 15*(j+1))) for j in range(7)]
        for direction in range(1, 8):
            chosen = (groups[j-1] for j in range(1,8) if (j & direction).bit_count() % 2)
            result.append(sum(1 << site for site in chain.from_iterable(chosen)))
    return tuple(result)


def balanced_star_clauses(scopes, copies=16):
    """Use both tag parities and both exterior literal orientations in each quartet."""
    if copies < 4 or copies % 4:
        raise ValueError("the repetition must be a positive multiple of four")
    from overlapping_matching_error_patches import indices
    count = len(scopes)*copies
    clauses = []
    for j, scope in enumerate(scopes):
        names = [count + 1 + site for site in indices(scope)]
        if len(names) != 60:
            raise ValueError("the printer needs sixty distinct names per star")
        for copy in range(copies):
            pivot = 1+copies*j+copy
            sign = 1 if copy%2 == 0 else -1
            slots = [sign*v for v in names]
            if copy%4 >= 2:
                slots[0] = -slots[0]
            clauses.extend((pivot if t < 15 else -pivot, slots[2*t], slots[2*t+1])
                           for t in range(30))
    return clauses
