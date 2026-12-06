"""Print a strong-YES, positive weak-loss gap and extend any supplied triple selection."""

from collections import defaultdict
from itertools import product

from five_use_sat_with_the_received_majority_rainbow_gauge import (
    COLORS, PORT, compile_fixed, fixed_block, shifted,
)


def element_scopes(shores, triples):
    """Rows are named elements. Each free bit selects one triple from the received list."""
    shores = tuple(tuple(shore) for shore in shores)
    triples = tuple(tuple(triple) for triple in triples)
    if len(shores) != 3 or not all(shores) or any(len(set(s)) != len(s) for s in shores):
        raise ValueError("expected three nonempty shores with distinct names on each")
    if len(set(triples)) != len(triples) or any(len(triple) != 3 for triple in triples):
        raise ValueError("expected distinct triples")
    names = tuple(set(shore) for shore in shores)
    incidences = defaultdict(list)
    for bit, triple in enumerate(triples):
        for side, name in enumerate(triple):
            if name not in names[side]:
                raise ValueError("a triple endpoint is outside its shore")
            incidences[side, name].append(bit)
    rows = tuple(tuple(incidences[side, name]) for side, s in enumerate(shores) for name in s)
    if any(len(row)>3 for row in rows):
        raise ValueError("a matching element has more than three occurrences")
    return rows


def matching_image(shores, triples):
    scopes = element_scopes(shores, triples)
    if not all(scopes):
        # Every pair of even triples on a binary cube intersects. No perfect cover exists.
        even = tuple(t for t in product((0, 1), repeat=3) if sum(t)%2 == 0)
        scopes = element_scopes(((0, 1),)*3, even)
    return compile_fixed(scopes)


def block_word(roles, level):
    """Meet prescribed interface bits and disable only incompatible selected root orbits."""
    arity = len(roles)
    block = fixed_block(arity)
    choice = next((i for i, bit in enumerate(roles) if bit), 0)
    bits = [False] + [phase[choice]==level for phase in block.phases]
    first_port = 1 + len(block.root_names)
    for j, role in enumerate(roles):
        bank = tuple(pair[role]==level for pair in PORT)
        bits[first_port+12*j:first_port+12*(j+1)] = 2*bank
    disabled = []
    for u in block.root_names:
        if u[choice] != level:
            continue
        if all(bits[abs(lit)] == (lit>0) for lit in block.tasks[u]):
            continue
        disabled.append(u)
        for offset in COLORS:
            v = shifted(u, offset)
            bits[block.root_names[v]] = True
            for name in block.guard_sites[v]:
                bits[name] = True
    return tuple(map(int, bits[1:])), tuple(disabled)


def regular_word(image, copies, selected):
    """An actual Boolean word on all fifteen numbered copies, from an arbitrary subfamily."""
    result = {}
    cost = 0
    for level in COLORS:
        values = {}
        for source_row, mapping in zip(image.source, image.names, strict=True):
            roles = tuple(selected[v] for v in source_row)
            bits, disabled = block_word(roles, level)
            cost += 5*len(disabled)
            for v, bit in zip(mapping, bits, strict=True):
                if values.setdefault(v, bit) != bit:
                    raise AssertionError("the two owners disagree on a shared port")
        for v, bit in values.items():
            for index in range(5):
                result[copies[v, level, index]] = bit
    return result, cost


def regular_cost_per_copy(scopes):
    # Fifteen exact-five copies of n input sites contain 25n clauses.
    return sum({1: 120, 2: 710, 3: 4620}[len(row)] for row in scopes)
