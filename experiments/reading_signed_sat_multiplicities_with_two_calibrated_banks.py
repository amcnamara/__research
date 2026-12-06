"""Read signed occurrence triangles and calibrate two observed banks on the same print."""

from collections import Counter, defaultdict
from dataclasses import dataclass

import networkx as nx

from charged_quartet_cuts_on_expanding_sat_sources import majority_word
from choosing_pivot_polarities_before_exterior_pairs import forest_word, parity_error
from direct_native_costs_on_pooled_numbered_sat_stars import ordered_star_signature
from numbering_and_sibling_pairs_on_both_native_sat_printers import full_block_quotients, record_from_native
from ordered_connected_words_from_weighted_signed_cuts import block_lengths
from replaying_cut_orientations_on_the_numbered_folded_quotient import complete_literal_word


@dataclass(frozen=True)
class Incidence:
    owner: int
    bank: int
    parity: int


@dataclass
class MeasuredPacket:
    counts: Counter
    frequency_votes: Counter
    # For each triangle, the signed clause and the edge, owner and bank of each side.
    triangles: tuple
    # Each paired observation reports an old scope and two complementary parity demands.
    probes: tuple
    padding: tuple


def occurrence_edges(stars, coordinates):
    """Calibrate signed triangle owners and donated rows from their printed bank incidences."""
    signatures = {}
    multiplicities = Counter()
    for pivot, star in sorted(stars.items()):
        banks = ordered_star_signature(star, coordinates)
        owner = signatures.setdefault(min(banks, banks[::-1]), pivot)
        multiplicities[owner] += 1
    by_edge = defaultdict(list)
    for banks, owner in signatures.items():
        for bank, arm in enumerate(banks):
            for a, b, bad in arm:
                by_edge[a, b].append(Incidence(owner, bank, 1 ^ bad))

    graph = nx.Graph()
    graph.add_edges_from(by_edge)
    marker_edges = set()
    cycles = []
    larger = []
    for sites in nx.connected_components(graph):
        if len(sites) == 2:
            continue
        edges = tuple(sorted(tuple(sorted(e)) for e in graph.subgraph(sites).edges))
        if len(sites) != 3 or len(edges) != 3:
            larger.append(frozenset(sites))
            continue
        cycles.append(edges)
        marker_edges.update(edges)
    roles = Counter(r.owner for edge in marker_edges for r in by_edge[edge])
    if not cycles or any(n not in (1, 5) for n in roles.values()):
        raise ValueError("invalid number of triangle incidences on a bank signature")
    counts = Counter()
    triangles = []
    anchors = {}
    for cycle in cycles:
        primary = []
        donated = []
        for edge in cycle:
            rows = by_edge[edge]
            owners = [r for r in rows if roles[r.owner] == 5]
            if len(owners) != 1 or any(r.parity != owners[0].parity for r in rows):
                raise ValueError("the triangle has no unique signed occurrence owner")
            primary.append((edge, owners[0]))
            donated.extend((r, owners[0]) for r in rows if roles[r.owner] == 1)
        clause = tuple(sorted((r.owner if r.bank == 0 else -r.owner for _, r in primary), key=abs))
        if len(set(map(abs, clause))) != 3 or sum(r.parity for _, r in primary) % 2 != 1:
            raise ValueError("expected a frustrated triangle with three different selectors")
        counts[clause] += 1
        triangles.append((clause, primary))
        for r, owner in donated:
            anchors[r.owner] = clause, owner.owner, r.bank ^ owner.bank
    return by_edge, marker_edges, counts, triangles, anchors, roles, multiplicities, larger


def read_packet(stars, coordinates):
    """Identify old selectors by their five triangle incidences, before inspecting masses."""
    by_edge, marker_edges, counts, triangles, anchors, roles, multiplicities, larger = occurrence_edges(
        stars, coordinates)
    if larger:
        raise ValueError("expected isolated pairs and occurrence triangles")
    # A calibrated row is on the same old query, up to a bank switch read at its donation.
    probes = []
    padding = []
    frames = {}
    used_anchors = set()
    for edge, rows in by_edge.items():
        if edge in marker_edges:
            continue
        if len(rows) == 1:
            padding.append((edge, rows[0].parity))
            continue
        if len(rows) != 2 or rows[0].parity == rows[1].parity:
            raise ValueError("paired records must give opposite demands")
        calibration = [r for r in rows if r.owner in anchors]
        tests = [r for r in rows if r.owner not in roles]
        if len(calibration) != 1 or len(tests) != 1:
            raise ValueError("missing a measured link to a unique old triangle")
        c, h = calibration[0], tests[0]
        used_anchors.add(c.owner)
        clause, variable, shift = anchors[c.owner]
        cal_side = c.bank ^ shift
        setting = variable, 1 ^ cal_side ^ h.bank
        if frames.setdefault(h.owner, setting) != setting:
            raise ValueError("two arms require different old pivot conventions")
        probes.append((edge, clause, variable, cal_side, c.parity))
    if not probes or not anchors:
        raise ValueError("missing opposite-arm observations")
    votes = Counter()
    for owner, (row, _, _) in anchors.items():
        if owner not in used_anchors:
            votes[row] += multiplicities[owner]
    if votes:
        if votes.keys() != counts.keys():
            raise ValueError("frequency observations must cover every signed clause")
        totals = Counter()
        for row, n in votes.items():
            for v in row:
                totals[abs(v)] += n
        for row, n in votes.items():
            estimates = {divmod(5*n, totals[abs(v)]) for v in row}
            if len(estimates) != 1:
                raise ValueError("the endpoints disagree on a measured occurrence count")
            count, remainder = estimates.pop()
            if remainder or not 1 <= count <= 5:
                raise ValueError("the signature frequencies do not give a positive integral count")
            counts[row] = count
    return MeasuredPacket(counts, votes, tuple(triangles), tuple(probes), tuple(padding))


def distinct_representative_word(clauses):
    """Satisfy each distinct signed clause using a different matched variable."""
    support = {tuple(sorted(row, key=abs)) for row in clauses}
    graph = nx.Graph()
    graph.add_edges_from((row, abs(v)) for row in support for v in row)
    match = nx.algorithms.bipartite.maximum_matching(graph, top_nodes=support)
    if any(row not in match for row in support):
        raise ValueError("the distinct clauses have no saturating matching")
    word = {abs(v): 0 for row in support for v in row}
    for row in support:
        v = match[row]
        word[v] = int(v in row)
    return word


def exterior_at_local_labels(packet, center):
    # Each recorded signed clause excludes one corner. Break a distance-one tie
    # by the first old selector in the numbered input, independent of its gauge.
    repairs = {}
    for row in packet.counts:
        false = all(center[abs(v)] == (v < 0) for v in row)
        repairs[row] = min(map(abs, row)) if false else None
    def bit(row, v):
        return center[v] ^ (repairs[row] == v)

    return exterior_at_received_bits(packet, bit)


def exterior_at_received_bits(packet, bit):
    """Solve the observed parity demands for one allowed point on each old scope."""
    equations = list(packet.padding)
    for row, edges in packet.triangles:
        for edge, r in edges:
            if bit(row, r.owner) == r.bank:
                equations.append((edge, r.parity))
    for edge, row, v, cal_side, cal_parity in packet.probes:
        equations.append((edge, cal_parity ^ (bit(row, v) != cal_side)))
    signed = [(a, b if parity else -b) for (a, b), parity in equations]
    values = forest_word(signed)
    if parity_error(signed, values):
        raise ValueError("the requested local evaluations disagree")
    for _, edges in packet.triangles:
        for edge, _ in edges:
            for v in edge:
                values.setdefault(v, 0)
    return values


@dataclass
class NativeComparison:
    length: int | None
    packet: MeasuredPacket
    centers: dict
    readouts: dict


def numbered_occurrence_comparisons(printed, *, additional_centers=None, additional_sections=None):
    """Yield all recognized physical and quotient charts, with both complete words per rule."""
    printed = tuple(map(tuple, printed))
    record, decorated = record_from_native(printed)
    stars = {s.pivot: record.rows[30*i:30*(i+1)] for i, s in enumerate(record.stars)}
    physical = {abs(v): abs(v) for row in printed for v in row}
    sites = {abs(v) for _, a, b in record.rows for v in (a, b)}

    def charts():
        yield None, {v: (v, 0) for v in sites}
        for length, quotient in full_block_quotients(record, block_lengths(len(stars))):
            yield length, quotient.coordinates

    for length, coords in charts():
        try:
            packet = read_packet(stars, coords)
        except ValueError:
            continue
        centers = {"weighted": majority_word(packet.counts.elements()),
                   "distinct": majority_word(packet.counts)}
        try:
            centers["matched"] = distinct_representative_word(packet.counts)
        except ValueError:
            pass
        for name, choose in (additional_centers or {}).items():
            if name in ("weighted", "distinct", "matched"):
                raise ValueError("the supplied center duplicates a built-in reader name")
            word = choose(packet.counts)
            if word is not None:
                centers[name] = word
        sections = {name: (name, exterior_at_local_labels) for name in centers}
        for name, (base, read) in (additional_sections or {}).items():
            if base not in centers and base in (additional_centers or {}):
                continue
            if name in sections or base not in centers:
                raise ValueError("each added section needs a new name and a computed center")
            sections[name] = base, read
        readouts = {}
        for rule, (base, read) in sections.items():
            try:
                values = read(packet, centers[base])
            except ValueError:
                if rule in centers:
                    raise
                # An optional section can require a smaller family of measured packets.
                continue
            bits = {v: values[coords[v][0]] ^ coords[v][1] for v in sites}
            readouts[rule] = tuple(complete_literal_word(printed, record.rows, decorated, physical, stars,
                                                         {v: b ^ flip for v, b in bits.items()})
                                   for flip in (0, 1))
        yield NativeComparison(length, packet, centers, readouts)


def numbered_occurrence_comparison(printed):
    """Retain the recognized chart with minimum actual weighted-majority maximum and sum."""
    def cost(result):
        scores = [c for _, c in result.readouts["weighted"]]
        return max(scores), sum(scores)
    return min(numbered_occurrence_comparisons(printed), key=cost, default=None)
