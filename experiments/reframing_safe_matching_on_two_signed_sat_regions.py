"""Choose an old-variable frame, then run the original safe-slot SAT service rule."""

from collections import Counter, defaultdict
from dataclasses import dataclass

from binary_low_services_on_numbered_sat import BinaryLowSource
from matched_components_at_the_clause_cutoff import maximum_matching
from recover_signed_stars_from_pauli_fibers import potentials


@dataclass
class MatchingFrame:
    signed_names: dict
    reference: dict
    word: dict
    unmatched_roots: int
    changed_highs: int
    matching_size: int


def internal_representatives(edges):
    """Cover a directed graph of minimum undirected degree two by in/out port sets with distinct nominees."""
    incoming, outgoing = defaultdict(list), defaultdict(list)
    for edge, (a, b) in edges.items():
        if a == b:
            raise ValueError("supply loopless edges before suppressing directed paths")
        outgoing[a].append(edge)
        incoming[b].append(edge)
    vertices = set(incoming) | set(outgoing)
    if any(len(incoming[h])+len(outgoing[h]) < 2 for h in vertices):
        raise ValueError("an internal vertex has degree below two")
    junctions = sorted(h for h in vertices if (len(incoming[h]), len(outgoing[h])) != (1, 1))
    stops = set(junctions)
    paths = {}
    used = set()
    before, after = defaultdict(list), defaultdict(list)
    for a in junctions:
        for start in outgoing[a]:
            path = [start]
            b = edges[start][1]
            while b not in stops:
                edge, = outgoing[b]
                path.append(edge)
                b = edges[edge][1]
            paths[start] = (a, b, path)
            used.update(path)
            after[a].append(start)
            before[b].append(start)

    # The remaining components consist entirely of directed cycles.
    chosen = {b: edge for edge, (_, b) in edges.items() if edge not in used}
    flipped = {h for h in junctions if not before[h]}
    stack = list(flipped)
    while stack:
        for edge in after[stack.pop()]:
            b = paths[edge][1]
            if len(before[b]) == 1 and b not in flipped:
                flipped.add(b)
                stack.append(b)

    nominated, crossing = {}, {}
    for h in junctions:
        candidates = after[h] if h in flipped else before[h]
        shared = []
        for edge in candidates:
            a, b, _ = paths[edge]
            if (a in flipped) == (b in flipped):
                nominated[h] = edge
                break
            shared.append(edge)
        else:
            if len(shared) < 2:
                raise ArithmeticError("a remaining vertex needs two crossing choices")
            crossing[h] = shared
    matched, _ = maximum_matching(crossing, crossing)
    if len(matched) != len(crossing):
        raise ArithmeticError("the crossing incidence failed Hall's condition")
    nominated.update(matched)
    for edge, (a, b, path) in paths.items():
        take_left = a in flipped and (nominated[a] == edge or nominated[b] != edge)
        if take_left:
            if nominated[a] == edge:
                chosen[a] = path[0]
            for current in path[1:]:
                chosen[edges[current][0]] = current
        else:
            if b in flipped:
                raise ArithmeticError("neither selected endpoint serves the path")
            if nominated[b] == edge:
                chosen[b] = path[-1]
            for current in path[:-1]:
                chosen[edges[current][1]] = current
    if chosen.keys() != vertices or len(set(chosen.values())) != len(vertices):
        raise ArithmeticError("the expanded nominees are not distinct")
    return chosen


def signed_rows(counts, names):
    return Counter({tuple((1 if lit > 0 else -1) * names[abs(lit)] for lit in row): weight
                    for row, weight in counts.items()})


def ordered_signed_names(lows, first_sites, word):
    """Give prescribed matched lows the earliest names, their selected endpoint first, and zero as the fill."""
    names = {}
    for low in sorted(lows, key=lambda item: (item not in first_sites, item)):
        for site in sorted(low, key=lambda v: (v != first_sites.get(low), v)):
            names[site] = (1 - 2*word[site]) * (len(names)+1)
    return names


def matching_frame(counts):
    """Read the two service regions from the signed old clauses; return a checked change of frame."""
    source = BinaryLowSource(counts)
    forks, triples = set(source.forks), set(source.ternary)
    if not forks or not triples:
        raise ValueError("expected both fork and three-choice highs")
    neighbors = {high: {} for high in source.forks}
    incident = defaultdict(dict)
    second_choices = {}
    for low, ends in source.ends.items():
        (a, p), (b, q) = ends
        if a in forks and b in forks:
            sides = int(bool(source.highs[a].maximal[0] & p)) ^ int(bool(source.highs[b].maximal[0] & q))
            parity = 1 ^ sides
            if a == b or neighbors[a].setdefault(b, parity) != parity:
                raise ValueError("inconsistent internal region")
            neighbors[b][a] = parity
            incident[a][low] = p
            incident[b][low] = q
        else:
            second_choices[low] = {(h, index): port for h, port in ends if h in triples
                                   for index in range(2)}
    if any(len(incident[h]) < 2 for h in forks):
        raise ValueError("an internal fork has fewer than two incident lows")

    phases = potentials(neighbors)
    masks = {h: source.highs[h].maximal[phases[h]] for h in source.forks}
    oriented = {}
    for h in source.forks:
        for low, port in incident[h].items():
            if masks[h] & port:
                other, = (k for k, _ in source.ends[low] if k != h)
                oriented[low] = other, h
    missing = len(forks-{b for _, b in oriented.values()})
    first = internal_representatives(oriented)
    second, _ = maximum_matching(second_choices, second_choices)
    if len(first) != len(forks) or len(second) != len(second_choices):
        raise ValueError("the two required service matchings do not saturate")

    demands = Counter()
    first_sites = {}
    for low, (h, i) in second.items():
        port = second_choices[low][h, i]
        demands[h] |= port
        first_sites[low] = h[port.bit_length()-1]
    reference = source.fill(demands | Counter(masks))
    if source.cost(reference):
        raise ArithmeticError("the exact-one orientation and three-choice matching did not cover every low")
    changed = 0
    for h, low in first.items():
        port = incident[h][low]
        first_sites[low] = h[port.bit_length()-1]
        if not masks[h] & port:
            masks[h] ^= 7
            changed += 1
        demands[h] = masks[h]
    center = source.fill(demands)
    if source.cost(center):
        raise ArithmeticError("the expanded service choices failed an original signed low")

    # The low scopes partition all old sites. Process the prescribed matching first at its intended ends.
    names = ordered_signed_names(source.lows, first_sites, center)
    changed_source = BinaryLowSource(signed_rows(counts, names))
    actual = changed_source.fit().word
    returned = {v: actual[abs(w)] ^ (w < 0) for v, w in names.items()}
    if returned != center:
        raise ArithmeticError("the unmodified matching did not return the prescribed word in its new frame")
    return MatchingFrame(names, reference, returned, missing, changed, len(first_sites))
