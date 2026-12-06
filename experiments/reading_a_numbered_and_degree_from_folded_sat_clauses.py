"""Recover a two-input query and certify a shared name from actual numbered signed rows."""

from dataclasses import dataclass
from itertools import product

import networkx as nx

from charged_quartet_cuts_on_expanding_sat_sources import majority_word
from exact_folded_sat_domains_by_signed_bank_degrees import degree_witnesses
from exclusive_folded_sat_names_from_signed_components import partial_word, separate_components
from numbering_and_sibling_pairs_on_both_native_sat_printers import record_from_native
from odd_right_characters_from_recovered_signed_sat_domains import odd_word_at_points
from odd_right_labels_for_conditioned_folded_sat_queries import SharedRightCharacters
from optimized_pivot_prices_for_odd_sat_characters import minority_word
from reading_signed_sat_multiplicities_with_two_calibrated_banks import (
    MeasuredPacket, exterior_at_local_labels, occurrence_edges,
)
from replaying_cut_orientations_on_the_numbered_folded_quotient import complete_literal_word


@dataclass
class NativeDegreeRead:
    axes: tuple
    triangles: tuple
    truth: dict
    optional: tuple
    shared: dict
    index_anchors: tuple
    membership: dict
    baseline_membership: dict
    supports: dict
    words: dict


class UnequalArmSizes(ValueError):
    def __init__(self, sizes, tight, conservative):
        super().__init__("the observed predicate has unequal optional sizes across signed domains")
        self.sizes = sizes
        self.tight = tight
        self.conservative = conservative


def common_partner_index(stars, anchors, hub, partners, alphabet):
    """A received clique and its contacts force every partner to one residual index."""
    anchors = tuple(sorted(set(anchors)))
    if len(anchors)+2 != alphabet or set(anchors) & (set(partners)|{hub}):
        raise ValueError("the fixed injection alphabet needs exactly I-2 other anchor names")
    required = {v:0 for v in (*anchors,hub,*partners)}
    index = {v:1 << j for j,v in enumerate(anchors)}
    all_anchors = (1 << len(anchors))-1
    for star in stars.values():
        names = {abs(v) for _,a,b in star for v in (a,b)}
        common = sum(index[v] for v in names & index.keys())
        for v in names & required.keys():
            required[v] |= common
    if any(mask != all_anchors for mask in required.values()):
        raise ValueError("missing a required anchor-to-anchor or anchor-to-partner cooccurrence")
    return anchors


def numbered_and_degree_word(printed, *, compare_separator=False, alphabet=224):
    """Measure the left truth table before reading its distinct proper neighbors."""
    printed = tuple(map(tuple, printed))
    record, decorated = record_from_native(printed)
    identity = {abs(v):abs(v) for row in printed for v in row}
    def finish(exterior, flip, stars):
        return complete_literal_word(printed, record.rows, decorated, identity, stars,
                                     {v:b ^ flip for v,b in exterior.items()})
    return read_degree_chart(record, finish, compare_separator=compare_separator, alphabet=alphabet)


def packed_and_degree_word(filename, *, alphabet, compare_separator=False):
    """Validate the entire binary file of native clauses and return four packed physical words."""
    from packed_numbered_words_on_physical_sat_conflicts import PackedNative

    native = PackedNative(filename)
    return read_degree_chart(native.raw, lambda exterior,flip,stars: native.word(exterior,flip),
                             compare_separator=compare_separator, alphabet=alphabet)


def read_degree_chart(record, finish, *, compare_separator, alphabet):
    stars = {s.pivot: record.rows[30*j:30*(j+1)] for j, s in enumerate(record.stars)}
    sites = {abs(v) for _,a,b in record.rows for v in (a,b)}
    edges, markers, counts, triangles, anchors, _, _, larger = occurrence_edges(
        stars, {v:(v,0) for v in sites})
    if len(larger) != 2:
        raise ValueError("expected an unlabelled gate chart and a target chart")
    gate, target = sorted(larger,key=len)
    if len(gate) != 9 or len(target) < 4:
        raise ValueError("the four observed selector tests need a nine-name gate")
    gate_queries = {r.owner for e,rs in edges.items() if e[0] in gate for r in rs if r.owner not in anchors}
    repeated_pairs = {e for e,rs in edges.items() if e not in markers and e[0] not in gate | target and len(rs)>1}
    reference = [e for e in repeated_pairs if gate_queries and gate_queries <= {r.owner for r in edges[e]}]
    if len(reference) != 1:
        raise ValueError("the repeated nonlinear query has no unique calibration edge")
    ref = reference[0]
    signs = {r.parity for r in edges[ref]}
    if len(signs) != 1:
        raise ValueError("opposite demands at the bank reference")
    correlated = {r.owner:r.bank for r in edges[ref]}
    observed_scopes = set()
    tests = []
    payload = []
    pads = [(ref, signs.pop())]
    for e,rs in edges.items():
        if e in markers or e == ref:
            continue
        if e in repeated_pairs:
            if len({r.parity for r in rs}) != 1 or any(r.owner not in correlated for r in rs):
                raise ValueError("the repeated anchor pair lacks one signed nonlinear frame")
            pads.append((e,rs[0].parity))
            continue
        block = tests if e[0] in gate else payload if e[0] in target else None
        if block is None:
            parities = {r.parity for r in rs}
            if len(parities) != 1:
                raise ValueError("a padding edge has incompatible observed signs")
            pads.append((e,parities.pop()))
            continue
        demands = set()
        for r in rs:
            if r.owner in anchors:
                row, axis, offset = anchors[r.owner]
                observed_scopes.add(tuple(map(abs,row)))
                key, side = axis, r.bank ^ offset
            elif r.owner in correlated:
                key, side = 'f', r.bank ^ correlated[r.owner]
            else:
                raise ValueError("a measured edge has no signed left-query link")
            demands.add((1 ^ r.parity,key,side))
        if len(demands) != 1:
            raise ValueError("repeated records disagree on the calibrated arm or sign")
        block.append((*e,*demands.pop()))
    scopes = tuple(sorted(observed_scopes))
    if len(scopes) != 2 or len(set(scopes[0]+scopes[1])) != 6:
        raise ValueError("the reconstructed gate donors must lie on two disjoint old triples")
    axes = scopes[0] + scopes[1]
    inputs = sorted({q for _,_,_,q,_ in tests if q != 'f'})
    if len(inputs) != 2 or not all(len(set(inputs)&set(s)) == 1 for s in scopes):
        raise ValueError("the gate tests must query one bit in each old triple")

    def active(records, assignment):
        return [(a,b,h) for a,b,h,q,side in records if assignment[q] == side]

    truth = {}
    gate_words = {}
    for point in product((0,1), repeat=2):
        options = []
        for outcome in (0,1):
            assignment = dict(zip(inputs,point,strict=True)) | {'f':outcome}
            solution = partial_word(tuple(sorted(gate)), active(tests,assignment), len(gate))
            if solution is not None:
                options.append((outcome,solution))
        if len(options) != 1:
            raise ValueError("the observed gate does not determine its two-input truth table")
        truth[point], gate_words[point] = options[0]
    if sorted(truth.values()).count(1) not in (1,3):
        raise ValueError("expected a signed conjunction or its complement")

    def assignment(y):
        result = {v:(y>>j)&1 for j,v in enumerate(axes)}
        result['f'] = truth[tuple(result[v] for v in inputs)]
        return result

    settings = {y:assignment(y) for y in range(64)}
    holes = [{sum((v<0)<<j for j,v in enumerate(row)) for row in counts if tuple(map(abs,row)) == scope}
             for scope in scopes]
    if any(not s for s in holes):
        raise ValueError("missing a signed old clause on a measured scope")
    sizes = {tuple(sum(settings[y]['f'] != side for y in range(64)
                       if y & 7 != h0 and y >> 3 != h1) for side in (0,1))
             for h0,h1 in product(*holes)}
    arms = [[],[]]
    for a,b,h,q,side in payload:
        if q == 'f':
            arms[side].append((a,b,h))
    if len(sizes) != 1:
        low, high = zip(*((min(p),max(p)) for p in zip(*sizes,strict=True)),strict=True)
        tight = degree_witnesses(arms,low,len(target))
        for hub,(side,_,_) in tight.items():
            neighbors = {b if a==hub else a for a,b,_ in arms[side] if hub in (a,b) and a != b}
            common_partner_index(stars,[v for edge in repeated_pairs for v in edge],hub,neighbors,alphabet)
        raise UnequalArmSizes(sizes,tight,degree_witnesses(arms,high,len(target)))
    optional = sizes.pop()
    shared = degree_witnesses(arms, optional, len(target))
    if len(shared) != 1:
        raise ValueError("the retained chart needs a unique excess-degree address")
    hub, (side, _, _) = next(iter(shared.items()))
    partners = {b if a==hub else a for a,b,_ in arms[side] if hub in (a,b) and a != b}
    certified = common_partner_index(stars, [v for edge in repeated_pairs for v in edge], hub, partners, alphabet)
    graph = nx.Graph()
    graph.add_nodes_from(target)
    graph.add_edges_from((a,b) for a,b,_,_,_ in payload)

    def tables(pieces):
        profiles = {}
        membership = {}
        for piece in pieces:
            roster = tuple(sorted(piece))
            table = {}
            for y,values in settings.items():
                word = partial_word(roster, active(payload,values), len(roster))
                if word is not None:
                    table[y] = word
            projections = [{(y>>(3*i)) & 7 for y in table} for i in range(2)]
            if len(table) != 49 or [len(s) for s in projections] != [7,7]:
                raise ValueError("the exclusive component does not identify a signed product")
            excluded = tuple((set(range(8))-s).pop() for s in projections)
            if excluded in profiles or any(h not in s for h,s in zip(excluded,holes,strict=True)):
                raise ValueError("duplicate or unknown signed-domain product")
            profiles[excluded] = table
            membership.update(dict.fromkeys(roster,excluded))
        return profiles, membership

    profiles, membership = tables(nx.connected_components(graph.subgraph(target-shared.keys())))
    baseline = {}
    if compare_separator:
        # On this retained family one shared name joins two equally sized groups.
        # The prior deletion algorithm gets that finite bound for the comparison.
        removed, pieces = separate_components(graph,1,(len(target)+1)//2)
        _, baseline = tables(pieces)
        if set(removed) != shared.keys() or baseline != membership:
            raise ValueError("the bounded separator and the signed degree test disagree")
    packet = MeasuredPacket(counts, {}, tuple(triangles), (), tuple(pads))
    sections = {}
    words = {}
    for name, choose in (('minority', minority_word),('majority',majority_word)):
        center = choose(counts.elements())
        exterior = exterior_at_local_labels(packet,center)
        exterior.update(gate_words[tuple(center[v] for v in inputs)])
        exterior.update(dict.fromkeys(shared,0))
        preferred = {v:center[v] for v in axes}
        sections[name] = {}
        for excluded,table in profiles.items():
            rows = [tuple(-v if h>>j & 1 else v for j,v in enumerate(scope))
                    for scope,h in zip(scopes,excluded,strict=True)]
            support = SharedRightCharacters(rows,preferred).right_labels(scopes)
            exterior.update(odd_word_at_points(table,support))
            sections[name][excluded] = support
        if exterior.keys() != sites:
            raise ValueError("the decoded chart left some physical exterior names unassigned")
        words[name] = tuple(finish(exterior, flip, stars) for flip in (0,1))
    return NativeDegreeRead(axes, tuple(triangles), truth, optional, shared, certified, membership, baseline, sections, words)
