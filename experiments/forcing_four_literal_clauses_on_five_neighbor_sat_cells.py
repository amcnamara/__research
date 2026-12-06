"""Explicit bounded-occurrence forcing clauses and connected five-neighbor ternary prints."""

from collections import Counter
from dataclasses import dataclass

import networkx as nx


# Instructions for the two independent bounded-degree split trees. The child indices are
# followed by the number of shortest clauses extended in each of two disjoint copies.
THREE = (None, (0,0,1,1), (1,0,2,1), (2,0,3,1), (3,3,2,2), (4,4,2,2))
FOUR = (None, (0,0,1,1), (1,0,2,1), (2,0,3,1), (3,0,4,1), (4,1,3,2),
        (5,0,4,1), (6,0,4,1), (7,4,2,3), (8,0,4,1), (9,7,3,2),
        (10,7,3,2), (11,0,4,1), (12,10,2,3), (13,12,3,2), (14,13,2,3),
        (12,9,2,3), (13,16,3,2), (15,17,2,3))


def split_formula(instructions, width):
    """Return an unsatisfiable CNF and one actual satisfying word after each single deletion."""
    next_site = 0

    def emit(index):
        nonlocal next_site
        if not index:
            return [()], [{}]
        left, right, nleft, nright = instructions[index]
        children = [emit(left), emit(right)]
        next_site += 1
        splitter = next_site
        extended, witnesses, anchor = [], [], []
        for side, ((rows, model), take) in enumerate(zip(children, (nleft, nright), strict=True)):
            short = sorted((j for j, row in enumerate(rows) if len(row) < width), key=lambda j: (len(rows[j]), j))
            if not 1 <= take <= len(short):
                raise ValueError("invalid split instruction")
            selected = set(short[:take])
            lit = -splitter if side else splitter
            extended.extend(row + (lit,) if j in selected else row for j, row in enumerate(rows))
            anchor.append(model[short[0]])
        for side, (_, models) in enumerate(children):
            witnesses.extend(word | anchor[1-side] | {splitter: side} for word in models)
        return extended, witnesses

    rows, witnesses = emit(len(instructions)-1)
    if {len(row) for row in rows} != {width}:
        raise ArithmeticError("split tree has an unfinished clause")
    return tuple(rows), witnesses


@dataclass
class ForcedFour:
    rows: tuple
    # Each private word satisfies the punctured template and sets its exposed literal false.
    private: dict


def force_four(source):
    """Replace each ternary by a private four-clause system at exactly its pointwise loss."""
    template, witnesses = split_formula(FOUR, 4)
    exposed = template[0][0]
    private = {}
    rows = []
    highest = max(abs(v) for row in source for v in row)
    width = len(witnesses[0])
    for index, row in enumerate(source):
        offset = highest + index*width

        def shift(lit):
            return (offset+abs(lit)) * (1 if lit > 0 else -1)

        rows.append((*row, shift(exposed)))
        rows.extend(tuple(map(shift, clause)) for clause in template[1:])
        private.update({offset+v: bit for v, bit in witnesses[0].items()})
    return ForcedFour(tuple(rows), private)


@dataclass
class RepeatedPairPrint:
    rows: tuple
    copies: dict
    # Generated four-clauses use the core names; other singleton names occur only in free cells.
    singletons: tuple
    active_cells: int
    free_cells: int


def regular_pair_print(four):
    """Compile each four-clause to a fresh pair with five distinct singleton neighbors."""
    four = tuple(map(tuple, four))
    degrees = Counter(abs(v) for row in four for v in row)
    if (not four or max(degrees.values()) > 5 or
            any(len(row) != 4 or 0 in row or len(set(map(abs, row))) != 4 for row in four)):
        raise ValueError("proper four-clauses of variable degree at most five are required")
    new = max(degrees)
    requests = []
    copies = {}
    for row in four:
        new += 1
        copies[new] = abs(row[-1])
        last = new if row[-1] > 0 else -new
        requests.append((*row, last))
    return regularize_pair_requests(requests, copies=copies)


def regularize_pair_requests(requests, *, copies=None):
    """Pad five signed sites per active cell to a connected exact-degree-five source."""
    requests = tuple(map(tuple, requests))
    if not requests or any(len(row) != 5 or 0 in row or len(set(map(abs, row))) != 5
                           for row in requests):
        raise ValueError("each active cell needs five distinct physical third sites")
    footprints = [list(map(abs, row)) for row in requests]
    degrees = Counter(v for sites in footprints for v in sites)
    if max(degrees.values()) > 5:
        raise ValueError("a third site already exceeds five occurrences")
    signs = Counter(v for row in requests for v in row)
    new = max(degrees)
    count_active = len(requests)
    free = len(degrees) - count_active
    if free < max(5-value for value in degrees.values()):
        # Five untouched singleton names fit five extra free cells without parallel incidence.
        for _ in range(5):
            new += 1
            degrees[new] = 0
        free += 5
    pads = [[] for _ in range(free)]
    cursor = 0
    for v in sorted(degrees):
        for _ in range(5-degrees[v]):
            pads[cursor % free].append(v)
            cursor += 1
    if any(len(set(pad)) != 5 or len(pad) != 5 for pad in pads):
        raise ArithmeticError("failed to regularize the simple incidence graph")
    footprints.extend(pads)
    graph = nx.Graph((~i, v) for i, group in enumerate(footprints) for v in group)
    pieces = list(nx.connected_components(graph))
    # Every edge of the regular bipartite graph lies on an alternating cycle.
    chosen_cell = None
    for component in pieces if len(pieces) > 1 else ():
        available = [~node for node in component if node < 0 and ~node >= count_active]
        if not available:
            raise ValueError("a disconnected active component has no free cell for a swap")
        cell = min(available)
        if chosen_cell is not None:
            footprints[chosen_cell][0], footprints[cell][0] = footprints[cell][0], footprints[chosen_cell][0]
        chosen_cell = cell

    rows = []
    for i, sites in enumerate(footprints):
        pair = new+2*i+1, new+2*i+2
        if i < count_active:
            literals = requests[i]
            corners = (0, 1, 2, 3, 3)
        else:
            literals = []
            for v in sites:
                lit = v if signs[v] <= signs[-v] else -v
                signs[lit] += 1
                literals.append(lit)
            corners = (0, 1, 2, 1, 2)
        for h, lit in zip(corners, literals, strict=True):
            rows.append((pair[0] if h&1 == 0 else -pair[0], pair[1] if h&2 == 0 else -pair[1], lit))
    return RepeatedPairPrint(tuple(rows), dict(copies or {}), tuple(sorted(degrees)), count_active, free)
