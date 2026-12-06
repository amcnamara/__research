"""Construct signed two-link presentations attaining the parity-plus-frame loss bound."""

from collections import Counter

import networkx as nx

from encoding_five_occurrence_sat_in_two_and_three_clause_scopes import literal_row
from independent_separating_parities_for_two_scope_sat import separating_parities, two_scope_word
from reframing_safe_matching_on_two_signed_sat_regions import signed_rows
from transporting_old_sat_words_to_safe_matching_frames import FrameTransport


def transported_parity_word(counts):
    """Use only the recovered signed old clauses and return bits in their incoming names."""
    system = FrameTransport(counts)
    return system.from_word(two_scope_word(counts).word).default_word


def central_lows(source):
    """Find the low joining the two distinguished singleton ports of each four-fork cell."""
    singleton = {h: next(m for m in source.highs[h].maximal if m.bit_count() == 1)
                 for h in source.forks}
    return {low for low, ends in source.ends.items() if all(singleton.get(h) == p for h, p in ends)}


def high_parity_deficit(counts):
    """Count central lows and paths between two forced attachment requests."""
    system = FrameTransport(counts)
    source = system.source
    pair_ports = {}
    for high in source.ternary:
        (mask, _), = separating_parities(system.holes[high])
        if mask.bit_count() != 2:
            raise ValueError("expected a three-choice high with a two-port separating parity")
        pair_ports[high] = mask
    graph = nx.MultiGraph()
    for low, ends in source.ends.items():
        if all(h in source.forks for h, _ in ends):
            continue
        slots = []
        for h, port in ends:
            if h in pair_ports:
                slots.append((h, bool(port & pair_ports[h])))
            elif h in source.forks and port in source.highs[h].maximal:
                slots.append((low, None))
            else:
                raise ValueError("expected an internal low or an attachment to a fork singleton")
        graph.add_edge(*slots)
    closed_paths = sum(sum(tag is None for _, tag in part) == 2
                       for part in nx.connected_components(graph))
    return len(central_lows(source)), closed_paths


def attachment_parities(counts):
    """Choose the free high-parity port at each subdivision to be its fork attachment."""
    system = FrameTransport(counts)
    serving = {v: v if system.preferred.get(v, 1) else -v for v in system.sites}
    counts = signed_rows(counts, serving)
    changed = {}
    for ends in system.source.ends.values():
        for (high, port), (other, _) in (ends, ends[::-1]):
            if high in system.source.ternary and other in system.source.forks:
                if high in changed:
                    raise ValueError("a subdivision must have only one fork attachment")
                changed[high] = (0, port, 7)
    result = Counter({row: count for row, count in counts.items()
                      if tuple(sorted(map(abs, row))) not in changed})
    for high, holes in changed.items():
        result.update(literal_row(high, corner) for corner in holes)
    return result


def attaining_frame(counts):
    """For the attachment-parity family, force the actual selected affine system's bad seed."""
    system = FrameTransport(counts)
    central = central_lows(system.source)
    first = {h[p.bit_length()-1] for low in central for h, p in system.source.ends[low]}
    order = sorted(system.sites, key=lambda v: (v not in first, v))
    numbers = {v: i if system.preferred.get(v, 1) else -i for i, v in enumerate(order, 1)}
    counts = signed_rows(counts, numbers)
    source = FrameTransport(counts).source
    central = central_lows(source)
    parity = two_scope_word(counts)
    omitted = set(parity.omitted)
    if len(omitted) != len(central) or any(
        len(omitted.intersection([low] + [h for h, _ in source.ends[low]])) != 1 for low in central
    ):
        raise ValueError("expected precisely one missing parity group per central low")

    cycles = nx.Graph()
    for low, ((left, p), (right, q)) in source.ends.items():
        if low not in central and left in source.forks and right in source.forks:
            cycles.add_edge(left, right, low=low, sites={left: left[p.bit_length()-1],
                                                         right: right[q.bit_length()-1]})
    word = dict(parity.word)
    for vertices in nx.connected_components(cycles):
        component = cycles.subgraph(vertices)
        if len(vertices) != 4 or set(dict(component.degree()).values()) != {2}:
            raise ValueError("the noncentral fork edges must form disjoint four-cycles")
        for left, right in nx.find_cycle(component):
            edge = component[left][right]
            sites, _ = parity.equations[edge["low"]]
            word[edge["sites"][left]] = 1
            word[edge["sites"][right]] = int(len(sites) == 1)
    if any(sum(word[v] for v in sites) % 2 != rhs for sites, rhs in parity.equations.values()):
        raise ArithmeticError("the oriented four-cycle fill left the selected affine fiber")
    gauges = {v: -v if bit else v for v, bit in word.items()}
    return signed_rows(counts, gauges)
