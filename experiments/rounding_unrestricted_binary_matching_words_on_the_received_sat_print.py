"""Round a weak SAT word into a cut of the recovered degree-two matching source."""

from collections import defaultdict
from dataclasses import dataclass
from functools import cache
from itertools import product

from networkx.utils import UnionFind

from five_use_sat_with_the_received_majority_rainbow_gauge import PORT, fixed_block
from inverting_the_fifteen_copy_fixed_phase_matching_print import recovered_print


@cache
def bank_label(bits):
    matches = [(role, level) for role, level in product(range(2), range(3))
               if all((a[role] != level or bit) and (a[role] != (level+1) % 3 or not bit)
                      for a, bit in zip(PORT, bits, strict=True))]
    if len(matches) != 1:
        raise ValueError("a satisfied block must give a unique role and level")
    return matches[0]


def round_labels(scopes, labels):
    """Give each level one flip and each unanchored vertex its own fair bit."""
    variables = sorted({v for edge in scopes.values() for v in edge})
    coins = {}
    for index, v in enumerate(variables, 3):
        if v in labels:
            role, level = labels[v]
            coins[v] = level, role
        else:
            coins[v] = index, 0

    # Store each nonconstant edge at the later of its two coins. Only these
    # edges can change their conditional mean when that coin is assigned.
    incoming = defaultdict(list)
    twice_mean = 0
    for u, v in scopes.values():
        (i, r), (j, s) = coins[u], coins[v]
        if i == j:
            twice_mean += 2 * (r == s)
            continue
        twice_mean += 1
        incoming[max(i, j)].append((min(i, j), r ^ s))
    chosen = {}
    for i in sorted({coin for coin, _ in coins.values()}):
        zero = sum(chosen[j] == parity for j, parity in incoming[i])
        one = len(incoming[i]) - zero
        chosen[i] = int(one < zero)
    selected = {v: chosen[i] ^ r for v, (i, r) in coins.items()}
    old_cost = sum(selected[u] == selected[v] for u, v in scopes.values())
    assert 2*old_cost <= twice_mean
    return selected, old_cost, twice_mean


@dataclass
class CompactCut:
    selected: dict
    old_cost: int
    weak_cost: int
    twice_mean: int
    labels: dict


def round_compact(scopes, mappings, bits):
    """Take one copy in local signed-template order, with its normalized physical word."""
    if mappings.keys() != scopes.keys() or any(len(edge) != 2 for edge in scopes.values()):
        raise ValueError("expected a complete arity-two component")
    rows = fixed_block(2).rows
    weak_cost = 0
    labels = {}
    for element, edge in scopes.items():
        word = [0] + [bits[v] for v in mappings[element]]
        loss = sum(not any(word[abs(x)] == (x > 0) for x in row) for row in rows)
        weak_cost += loss
        if loss:
            continue
        for j, v in enumerate(edge):
            start = 10 + 12*j
            left, right = (bank_label(tuple(word[k:k+6])) for k in (start, start+6))
            if left != right or labels.setdefault(v, left) != left:
                raise ValueError("incompatible labels on satisfied arity-two blocks")
    selected, old_cost, twice_mean = round_labels(scopes, labels)
    assert twice_mean <= weak_cost
    return CompactCut(selected, old_cost, weak_cost, twice_mean, labels)


@dataclass
class RepairedWord:
    selected: dict
    word: dict
    old_cost: int
    unpadded_input_cost: int
    output_cost: int


def repair_chart(chart, word):
    """Reuse an already certified anonymous regular chart for another complete weak word."""
    if any(len(edge) != 2 for edge in chart.scopes.values()):
        raise ValueError("the cut correspondence requires degree-two elements throughout")
    if word.keys() != chart.gauge.keys() or any(b not in (0, 1) for b in word.values()):
        raise ValueError("a full Boolean word on the received names is required")
    bits = {v: word[v] ^ gauge for v, gauge in chart.gauge.items()}

    # Pieces of a compact connected copy share actual bank names. Physical
    # copies of the same old component have the same recovered element set.
    groups = UnionFind(range(len(chart.pieces)))
    owner = {}
    for i, (_, _, mapping) in enumerate(chart.pieces):
        for v in mapping[9:33]:
            groups.union(i, owner.setdefault(v, i))

    by_component = defaultdict(list)
    for group in groups.to_sets():
        mappings = {chart.pieces[i][0]: chart.pieces[i][2] for i in group}
        if len(mappings) != len(group):
            raise ValueError("received compact copy contains a duplicate element")
        scopes = {e: chart.scopes[e] for e in mappings}
        by_component[frozenset(mappings)].append(round_compact(scopes, mappings, bits))

    selected = {}
    unpadded = 0
    for copies in by_component.values():
        if len(copies) != 15:
            raise ValueError("a recovered component must occur fifteen times")
        # Use a named order as deterministic tie-break between equally good cuts.
        best = min(copies, key=lambda c: (c.old_cost, tuple(sorted(c.selected.items()))))
        selected.update(best.selected)
        unpadded += sum(c.weak_cost for c in copies)
    old_cost = sum(selected[u] == selected[v] for u, v in chart.scopes.values())
    rebuilt, charged = chart.extend(selected)
    assert charged == 30*old_cost <= unpadded
    return RepairedWord(selected, rebuilt, old_cost, unpadded, charged)


def repair_numbered_word(rows, word):
    """The only inputs are the received regular signed clauses and a named weak word."""
    return repair_chart(recovered_print(tuple(rows)), word)
