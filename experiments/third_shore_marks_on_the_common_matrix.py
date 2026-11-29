"""Read the third address on the specified common-matrix prints and price their mean."""

from collections import defaultdict
from dataclasses import dataclass
from itertools import combinations

from recover_old_clauses_from_robust_reprints import decode_scopes, energy_interval, recover_parity_scopes
from word_maps_for_anonymous_robust_reprints import actual_hubs


# (number of inter-hub seams, number of adjacent pairs of those seams).
MARKS = {(7, 9), (6, 6)}


def clause_programs(geometry):
    """Map each private gate to its final clause, and recognize the direct third operand."""
    producer = {z: gid for gid, (_, _, z) in geometry.gates.items() if z != geometry.reference}
    parents, thirds = {}, set()
    for final, clause in geometry.final_clauses.items():
        inputs = geometry.gates[final][:2]
        direct = [v for v in inputs if v not in geometry.definitions
                  or geometry.definitions[v][0] == geometry.definitions[v][1]]
        if len(direct) != 1:
            raise ValueError("a final gate must have one direct false-literal operand")
        wire = direct[0]
        thirds.add(geometry.definitions[wire][0] if wire in geometry.definitions else wire)
        pending = [final]
        while pending:
            gid = pending.pop()
            if gid in parents:
                if parents[gid] != final:
                    raise ValueError("a clause-local gate has two final consumers")
                continue
            parents[gid] = final
            pending.extend(producer[v] for v in geometry.gates[gid][:2] if v in producer)
        if any(abs(v) == geometry.reference for v in clause):
            raise ValueError("an old clause cannot contain the internal reference wire")
    return parents, thirds


def marked_third_values(geometry):
    gate_clause, thirds = clause_programs(geometry)
    pins = {}
    near = geometry.clean_neighbors
    for pairs in actual_hubs(near):
        wire = geometry.wire_at[pairs[0][0]]
        if wire not in thirds:
            continue
        seams = [a for a, _ in pairs if len(near[a]) == 96]
        if len(seams) not in (6, 7):
            continue
        adjacent = sum(b in near[a] for a, b in combinations(seams, 2))
        if (len(seams), adjacent) not in MARKS:
            continue
        attached = [a for a, _ in pairs if len(near[a]) == 64]
        if not attached:
            continue
        if len(attached) != 1:
            raise ValueError("an occupied hub must meet just one gate module")
        gate = geometry.gate_at[geometry.module_at[attached[0]]]
        clause = geometry.final_clauses[gate_clause[gate]]
        charge = sum(literal > 0 for literal in clause) % 2
        if wire in pins and pins[wire] != (1 ^ charge):
            raise ValueError("marked occurrences give opposite third-wire values")
        pins[wire] = 1 ^ charge
    if pins.keys() != thirds:
        raise ValueError("a third operand has no occupied identifying mark")
    return pins


def residual_edges(clauses, pins):
    edges = []
    for clause in clauses:
        low = [abs(v) for v in clause if abs(v) not in pins]
        high = [abs(v) for v in clause if abs(v) in pins]
        if len(low) != 2 or len(high) != 1:
            raise ValueError("a packet clause must have two unpinned ports")
        charge = sum(v > 0 for v in clause) % 2
        edges.append((*low, charge ^ pins[high[0]]))
    return edges


def short_conflict(edges):
    """Double the length budget on the signed graph; return the first detected odd return."""
    named = sorted({v for a, b, _ in edges for v in (a, b)})
    index = {v: 2*j for j, v in enumerate(named)}
    reach = [1 << j for j in range(2*len(named))]
    for a, b, charge in edges:
        for bit in (0, 1):
            u, v = index[a]+bit, index[b]+(bit ^ charge)
            reach[u] |= 1 << v
            reach[v] |= 1 << u
    radius = 16*(2*len(edges)+1).bit_length()
    limit = (2*radius).bit_length()
    for step in range(limit+1):
        if any(words & (1 << (j ^ 1)) for j, words in enumerate(reach)):
            return True, step
        if step == limit:
            break
        following = []
        for words in reach:
            result, remaining = words, words
            while remaining:
                bit = remaining & -remaining
                remaining ^= bit
                result |= reach[bit.bit_length()-1]
            following.append(result)
        if following == reach:
            break
        reach = following
    return False, step


@dataclass(frozen=True)
class CommonMatrixReadout:
    third_values: dict
    old_word: dict | None
    interval: tuple
    squarings: int


def price_pinned_source(source, pins):
    edges = residual_edges(source.clauses, pins)
    conflict, steps = short_conflict(edges)
    count = len(edges)
    if conflict:
        lower, upper = (15*count+127)//128, count//8
        if lower > upper:
            raise ValueError("the stipulated far promise has an empty interval")
        return CommonMatrixReadout(pins, None, energy_interval(source, lower, upper), steps)
    neighbors = defaultdict(list)
    for a, b, charge in edges:
        neighbors[a].append((b, charge))
        neighbors[b].append((a, charge))
    word = dict(pins)
    for root in neighbors:
        if root in word:
            continue
        word[root] = 0
        pending = [root]
        while pending:
            u = pending.pop()
            for v, charge in neighbors[u]:
                bit = word[u] ^ charge
                if v in word:
                    if word[v] != bit:
                        raise ValueError("a delayed conflict violates the promised loss dichotomy")
                else:
                    word[v] = bit
                    pending.append(v)
    if any(not any(word[abs(v)] ^ (v < 0) for v in c) for c in source.clauses):
        raise ValueError("the constructed word fails an original clause")
    return CommonMatrixReadout(pins, word, energy_interval(source, 0, 0), steps)


def received_readout(printed_clauses):
    """The input consists of signed microscopic clauses, with the published layout promise."""
    source, geometry = decode_scopes(*recover_parity_scopes(printed_clauses), retain_geometry=True)
    return price_pinned_source(source, marked_third_values(geometry))
