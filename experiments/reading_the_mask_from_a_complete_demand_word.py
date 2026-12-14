"""Read the fixed template's control literals from *any* satisfying assignment.

Only indexed private SAT bits are used. No private coefficients, clause
answers or assumed filling algorithm are inputs to from_word.
"""

from functools import lru_cache

import numpy as np
from crossed_charge_graphs_with_separate_token_pools import module
from normalized_demand_rows_with_one_private_multiplier import inverse


@lru_cache(maxsize=16)
def local_ports(q, count):
    g, _, priv = module(q, count)
    where = {v: i for i, v in enumerate(priv)}
    return tuple(
        tuple(tuple(where[x] for x in groups[q, e]) for groups in (g.real, g.shift))
        for e in g.source.values()
    )


def port(index, q, row, col, rep):
    """Real and shifted color variable addresses at the positive constant."""
    g = index.shape[q]
    if (
        row not in range(len(index.neutral[q]))
        or col not in range(index.size)
        or rep not in range(g.copies)
    ):
        raise IndexError((q, row, col, rep))
    packet, u = divmod(q + (col * g.copies + rep) * 135 + 134, 40)
    shape, _, before = g.packet(packet)
    start = index.start[q] + row * g.private + before
    pair = local_ports(q, len(shape.slots))[u + int(packet > 0) * q]
    return tuple(tuple(start + x for x in names) for names in pair)


def from_word(index, q, row, col, word):
    """Decode one coefficient. A complete solution guarantees all local tests."""

    def one_hot(xs):
        bits = [word[x] for x in xs]
        if sum(bits) != 1 or bits.count(1) != 1:
            raise ValueError("missing or invalid color")
        return bits.index(1)

    positives = 0
    for rep in range(q - 1):
        real, shift = port(index, q, row, col, rep)
        b = (one_hot(real) - one_hot(shift)) % q
        if b not in (0, 1) or (not b and positives != rep):
            raise ValueError("invalid shift or positive-copy order")
        positives += 1 - b
    return (2 * positives - index.shape[q].copies) % q


def coordinates(generators):
    """Independent response columns and inverse for a public ternary mask basis."""
    A = np.array(generators, dtype=np.int64) % 3
    labels = []
    B = A.copy()
    for j in range(A.shape[1]):
        r = len(labels)
        pivot = next((i for i in range(r, len(A)) if B[i, j]), None)
        if pivot is None:
            continue
        B[[r, pivot]] = B[[pivot, r]]
        B[r] *= B[r, j]
        B[r] %= 3
        factors = B[:, j].copy()
        factors[r] = 0
        B = (B - factors[:, None] * B[r]) % 3
        labels.append(j)
        if len(labels) == len(A):
            return labels, inverse(3, A[:, labels])
    raise ValueError("dependent generators")


def recover(base, targets, anchors, generators, read):
    """Subtract public entries. The callback reads trits from words or clauses."""
    labels, transform = coordinates(generators)
    cols = [int(anchors[j]) for j in labels]
    diff = np.array([[int(read(3, i, j)) - int(base[i][j]) for j in cols] for i in targets])
    return diff @ transform % 3
