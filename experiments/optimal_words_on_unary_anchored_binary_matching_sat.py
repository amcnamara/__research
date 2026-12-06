"""Minimize received fixed-phase SAT loss when each triple has a unary element."""

from collections import Counter, defaultdict
from dataclasses import dataclass
from functools import cache
from itertools import product

from five_use_sat_with_the_received_majority_rainbow_gauge import PORT, fixed_block, shifted
from fixed_gauge_rainbow_sat_from_bounded_three_dimensional_matching import block_word
from inverting_the_fifteen_copy_fixed_phase_matching_print import recovered_print


def binary_price(a, b):
    if a[0] == b[0]:
        return 2 if a[1] == b[1] else 1
    return 0 if a[1] == b[1] else 2


@cache
def mixed_binary_word(a, b, sheet):
    """Extend both full six-site banks, disabling the minimum number of root orbits."""
    block = fixed_block(2)

    def incompatible(u):
        return any(u[j if role else 1-j] != level
                   for j, (role, level) in enumerate((a, b)))

    coordinate, level = min(product(range(2), range(3)), key=lambda p: sum(
        u[0] != u[1] and u[p[0]] == p[1] and incompatible(u) for u in block.root_names))
    level = (level + sheet) % 3
    bits = [0] + [int(u[coordinate] == level) for u in block.phases]
    for j, (role, color) in enumerate((a, b)):
        bank = [int(pair[role] == (color + sheet) % 3) for pair in PORT]
        start = 10 + 12*j
        bits[start:start+12] = bank * 2
    for u in block.root_names:
        if u[coordinate] == level and any(bits[abs(x)] != (x > 0) for x in block.tasks[u]):
            for offset in range(3):
                v = shifted(u, offset)
                bits[block.root_names[v]] = 1
                for site in block.guard_sites[v]:
                    bits[site] = 1
    return tuple(bits[1:])


def components(scopes):
    unary = Counter()
    neighbors = defaultdict(list)
    for row in scopes.values():
        if len(row) == 1:
            unary[row[0]] += 1
        elif len(row) == 2 and row[0] != row[1]:
            u, v = row
            neighbors[u].append(v)
            neighbors[v].append(u)
        else:
            raise ValueError("expected only unary elements and distinct binary ends")
    vertices = set(unary) | set(neighbors)
    if any(unary[v] == 0 or unary[v] + len(neighbors[v]) != 3 for v in vertices):
        raise ValueError("each triple must have three incidences including a unary one")

    seen = set()
    # Begin each path at an endpoint. The remaining components are cycles,
    # including a pair of vertices joined by two distinct elements.
    for root in sorted(vertices, key=lambda v: (len(neighbors[v]) == 2, v)):
        if root in seen:
            continue
        ordered = []
        v = root
        while v is not None:
            ordered.append(v)
            seen.add(v)
            v = next((u for u in neighbors[v] if u not in seen), None)
        yield ordered, len(neighbors[root]) == 2


def optimal_labels(scopes):
    labels = {}
    for vertices, cycle in components(scopes):
        even_path = not cycle and len(vertices) % 2 == 0
        for i, v in enumerate(vertices):
            if even_path:
                labels[v] = (1, 1) if i == 0 else (i % 2, 0)
            else:
                labels[v] = (1 - i % 2, 0)
    compact_price = sum(1 - labels[row[0]][0] if len(row) == 1
                        else binary_price(*(labels[v] for v in row))
                        for row in scopes.values())
    return labels, compact_price


@dataclass
class OptimalWord:
    labels: dict
    compact_loss: int
    word: dict
    loss: int


def optimal_numbered_word(received):
    """The only input is a signed regular ternary list in the certified image."""
    rows = tuple(received)
    chart = recovered_print(rows)
    labels, compact_loss = optimal_labels(chart.scopes)
    normalized = {}
    for element, sheet, mapping in chart.pieces:
        ends = [labels[v] for v in chart.scopes[element]]
        if len(ends) == 1:
            role, level = ends[0]
            bits, _ = block_word((role,), (level + sheet) % 3)
        else:
            bits = mixed_binary_word(*ends, sheet)
        for site, bit in zip(mapping, bits, strict=True):
            if normalized.setdefault(site, bit) != bit:
                raise ValueError("the recovered banks disagree on a named site")
    word = {v: bit ^ chart.gauge[v] for v, bit in normalized.items()}
    loss = sum(not any(word[abs(x)] == (x > 0) for x in row) for row in rows)
    if loss != 15 * compact_loss:
        raise ValueError("the reconstructed word failed its signed row price")
    return OptimalWord(labels, compact_loss, word, loss)
