"""Combinatorial prices for exact-one resolution choices on independent partial edges."""

from itertools import product
from fractions import Fraction
from math import prod


# Bit 0 denotes the empty incidence; bits 1 and 2 denote its two singleton permissions.
PAIR = (0, 1, 2)
FULL = 0b111
FACES = (FULL, 0b011, 0b101, 0b001, 0b010, 0b100)
TESTS = tuple(product((-1, 0, 1), repeat=2))


def local_cells(face, signs):
    """Return the unchanged/unique-left/unique-right masks for a signed local test."""
    cells = [0, 0, 0]
    for state in PAIR:
        if not face >> state & 1:
            continue
        active = []
        for j, sign in enumerate(signs):
            if sign and bool(state & (1 << j)) == (sign == 1):
                active.append(j+1)
        if len(active) <= 1:
            cells[active[0] if active else 0] |= 1 << state
    return tuple(cells)


def exact_one_children(faces, signs):
    """Return each feasible pivot and its product of remaining physical permission faces."""
    local = tuple(local_cells(face, test) for face, test in zip(faces, signs, strict=True))
    zero = [entry[0] for entry in local]
    for i, entry in enumerate(local):
        for j in (1, 2):
            if entry[j]:
                child = zero.copy()
                child[i] = entry[j]
                if all(child):
                    yield 2*i+j-1, tuple(child)


def reachable_switches(schema, host):
    """Return the actual sign-row coordinates in the backwards dependency set of the empty clause."""
    start = len(host.clauses)
    switch_rows = set()
    reached = {len(schema.instructions)-1}
    for i in reversed(range(len(schema.instructions))):
        if i not in reached:
            continue
        ins = schema.instructions[i]
        if ins[0] == "R":
            reached.update(ins[1:3])
        elif isinstance(ins[1], int) and ins[1] >= start and (ins[1]-start)%8 == 7:
            switch_rows.add((ins[1]-start)//8)
    return switch_rows


def read_weight(face):
    """Potential for a fully read ternary pair once its raw addresses are fixed."""
    return (0, 1, Fraction(3, 2), 2)[face.bit_count()]


def read_product(faces):
    return prod(map(read_weight, faces))


def block_gain(touched):
    if touched < 1:
        raise ValueError("expected at least one tested full pair")
    if touched <= 2:
        return (2, 5)[touched-1]
    return touched * (1 << (touched-1))


def relaxed_prices(limit):
    """Exact maximal success counts when a tree can choose later tests after seeing a pivot."""
    values = [1]
    blocks = [()]
    for size in range(1, limit+1):
        gain, block = max((block_gain(m)*values[size-m], m) for m in range(1, size+1))
        values.append(gain)
        blocks.append((block, *blocks[size-block]))
    return values, blocks


def greedy_exclusions(k):
    """Finite explicit library of two-state product boxes covering the partial shore."""
    if k < 1:
        raise ValueError("expected a nonempty shore word")
    words = tuple(product(PAIR, repeat=k))
    boxes = []
    for excluded in words:
        covered = sum(1 << i for i, word in enumerate(words)
                      if all(s != t for s, t in zip(word, excluded)))
        boxes.append(covered)
    remaining = (1 << len(words))-1
    chosen = []
    while remaining:
        winner = max(range(len(words)), key=lambda i: (remaining & boxes[i]).bit_count())
        chosen.append(words[winner])
        remaining &= ~boxes[winner]
    return tuple(chosen)
