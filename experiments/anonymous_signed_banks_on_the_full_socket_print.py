"""Read signed exterior oppositions and the omission chain without pivot-copy labels."""

from collections import defaultdict
from dataclasses import dataclass

from networkx.utils import UnionFind

from choosing_pivot_polarities_before_exterior_pairs import forest_word, parity_error
from exterior_pair_waves_before_pivot_repair import role_rows
from gaussian_witnesses_on_signed_ordinary_triples import loss
from high_girth_tables_for_balanced_pivot_sources import optimal_word
from recovering_signed_five_row_paths import recover_printed_junctions
from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word


def component_profiles(grouped):
    """Keep the two banks unordered and use only the received exterior-pair components."""
    components = UnionFind()
    for star in grouped.values():
        for _, a, b in star:
            components.union(abs(a), abs(b))
    labels = {}
    for group in components.to_sets():
        labels.update(dict.fromkeys(group, min(group)))
    profiles = defaultdict(list)
    for pivot, star in grouped.items():
        banks = [[], []]
        for row in star:
            banks[row[0] < 0].append(row)
        signature = [tuple(sorted(labels[abs(a)] for _, a, _ in bank)) for bank in banks]
        if signature[0] > signature[1]:
            signature.reverse()
            banks.reverse()
        profiles[tuple(signature)].append((pivot, banks))
    return profiles


def bank_edges(stars, indices):
    return [(a, b) for _, banks in stars for index in indices for _, a, b in banks[index]]


def one_profile_word(rows, designation=None):
    """Try one recognizable bank or both banks, then price each pivot independently."""
    rows = tuple(rows)
    grouped = role_rows(rows, designation)
    profiles = component_profiles(grouped)
    ordered = tuple(row for star in grouped.values() for row in star)
    sites = {abs(a) for _, x, y in ordered for a in (x, y)}
    default = dict.fromkeys(sites, 0)
    best = optimal_word(ordered, default)
    result = loss(rows, best)
    for (left, right), stars in profiles.items():
        options = ((0, 1),) if left == right else ((0, 1), (0,), (1,))
        for indices in options:
            edges = bank_edges(stars, indices)
            signs = forest_word(edges)
            if parity_error(edges, signs):
                continue
            proposal = optimal_word(ordered, default | signs)
            price = loss(rows, proposal)
            if price < result:
                result, best = price, proposal
    return best, result


@dataclass
class OmissionChain:
    replication: int
    primary_groups: tuple
    directed: bool
    connector_pivots: frozenset
    autarky: dict


def packet_autarky(stars, opposed, boundary):
    """Return a partial word satisfying every packet row independently of its boundary."""
    constraints = bank_edges(stars, (opposed,))
    names = set()
    for _, pair in stars:
        left = [v for _, a, b in pair[opposed] for v in (a, b)]
        right = [v for _, a, b in pair[1 - opposed] for v in (a, b)]
        left_pins = [v for v in left if abs(v) in boundary]
        if len(left_pins) > 1 or sum(abs(v) in boundary for v in right) > 1:
            return None
        # An opposite constraint on (x,-y) makes the two original literals equal.
        constraints.extend((right[0], -v) for v in right[1:] + left_pins)
        names.update(map(abs, left + right))
    template = forest_word(constraints)
    if parity_error(constraints, template):
        return None
    partial = {v: template[v] for v in names - boundary}
    for pivot, pair in stars:
        b = pair[1 - opposed][0][1]
        common_truth = template[abs(b)] ^ (b < 0)
        partial[pivot] = int(pair[opposed][0][0] < 0) ^ common_truth
        for bank in pair:
            for row in bank:
                if not any(abs(v) in partial and partial[abs(v)] != (v < 0) for v in row):
                    raise ArithmeticError("connector clause lacks a fixed true literal")
    return partial


def omission_chain(rows):
    """Recover the omission path and verify one boundary-independent partial word."""
    profiles = component_profiles(role_rows(rows))
    smallest = min(map(len, profiles.values()))
    replication, remainder = divmod(smallest, 2 * 31**2)
    if remainder or not replication:
        raise ValueError("minimum profile does not have the omission multiplicity")
    body = UnionFind()
    primary = []
    packets = []
    boundary = set()
    for (left, right), stars in profiles.items():
        if len(stars) > smallest:
            body.union(*set(left + right))
            primary.append((left[0], tuple(p for p, _ in stars)))
            for _, banks in stars:
                for bank in banks:
                    boundary.update(abs(v) for _, a, b in bank for v in (a, b))
        else:
            if len(set(left)) != 1 or len(set(right)) != 1 or left == right:
                raise ValueError("minimum profile does not contain two separate shores")
            packets.append(((left[0], right[0]), stars))
    observed = set()
    for _, stars in packets:
        sites = {abs(v) for _, banks in stars for bank in banks for _, a, b in bank for v in (a, b)}
        boundary.update(sites & observed)
        observed.update(sites)
    groups = defaultdict(list)
    for label, pivots in primary:
        groups[body[label]].extend(pivots)
    neighbors = defaultdict(set)
    outgoing = set()
    directed = True
    partial = {}
    connector_ids = set()
    for sides, stars in packets:
        a, b = (body[v] for v in sides)
        if a == b or a not in groups or b not in groups or b in neighbors[a]:
            raise ValueError("connector does not join two separate primary groups")
        neighbors[a].add(b)
        neighbors[b].add(a)
        solutions = [packet_autarky(stars, i, boundary) for i in range(2)]
        feasible = [i for i, word in enumerate(solutions) if word is not None]
        if not feasible:
            raise ValueError("neither shore gives a universal connector word")
        selected = feasible[0]
        directed = directed and len(feasible) == 1
        outgoing.add((a, b) if selected == 0 else (b, a))
        partial.update(solutions[selected])
        connector_ids.update(p for p, _ in stars)
    ends = sorted(v for v in groups if len(neighbors[v]) == 1)
    if len(ends) != 2 or any(len(neighbors[v]) > 2 for v in groups):
        raise ValueError("primary incidence components do not form a path")
    first = ends[0]
    if directed and (first, next(iter(neighbors[first]))) not in outgoing:
        first = ends[1]
    order = [first]
    previous = None
    while True:
        following = neighbors[order[-1]] - {previous}
        if not following:
            break
        nxt = following.pop()
        directed = directed and (order[-1], nxt) in outgoing
        previous = order[-1]
        order.append(nxt)
    if len(order) != len(groups):
        raise ValueError("disconnected primary path")
    return OmissionChain(replication, tuple(tuple(groups[v]) for v in order),
                         directed, frozenset(connector_ids), partial)


def joined_profile_word(rows, chain):
    """Choose one profile per primary group and add the verified connector assignment."""
    grouped = role_rows(rows)
    result = dict.fromkeys((abs(v) for row in rows for v in row), 0)
    result.update(chain.autarky)
    total = 0
    for group in chain.primary_groups:
        primary = tuple(row for p in group for row in grouped[p])
        word, price = one_profile_word(primary, group)
        result.update(word)
        total += price
    if loss(rows, result) != total:
        raise ArithmeticError("the joined word lost clauses outside the primary groups")
    return result, total


def one_profile_printed(printed):
    printed = tuple(printed)
    rows, decorated, names = recover_printed_junctions(printed)
    word, price = one_profile_word(rows)
    return _physical_word(printed, rows, decorated, names, word, price), price
