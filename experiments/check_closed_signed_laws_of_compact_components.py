"""Check a missing central parity, arbitrary named projections, signed Gram matrices, and factor girth."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import isqrt
from random import Random

import networkx as nx

from a_satisfiable_charge_on_a_whole_component_cover import attach_charged_cycles
from affine_overlap_cuts import basis
from check_deterministic_star_sampling_on_separated_banks import star
from check_sat_loss_at_five_row_junctions import print_native
from check_small_components_of_the_balanced_exterior import pad
from check_unconditioned_three_occurrence_native_sources import literal_score, transformed
from check_whole_component_pivot_laws import cycle_clique
from closed_signed_laws_of_compact_components import (
    affine_word_law, closed_word_law, component_closure, component_scales, scope_names, shared_incidents,
)
from recovering_signed_five_row_paths import recover_printed_junctions
from semantic_walsh_rank import solve_equations
from separated_banks_at_balanced_stars import BankPlacement, PlacementBounds
from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word
from whole_component_pivot_laws import model_from_rows, phase


def one_cycle(h, charge):
    named_pivots = tuple(range(1, h+1))
    sites = tuple(range(h+1, 2*h+1))
    core = [(p if not charge or i else -p, sites[i], sites[(i+1) % h]) for i, p in enumerate(named_pivots)]
    return model_from_rows(pad(core, named_pivots, 2*h+1))


def same_law(left, right):
    return (left.names == right.names and len(left.moves) == len(right.moves) ==
            len(basis((*left.moves, *right.moves, left.origin ^ right.origin))))


def hidden_center():
    h = 8
    records = []
    for charged in (False, True):
        model = one_cycle(h, charged)
        center = max(model.sites, key=lambda c: len(model.sites[c]))
        pivots = sorted(model.interaction[center])
        leaves = [next(c for c in model.interaction[p] if c != center) for p in pivots]
        assert nx.is_tree(model.interaction)
        naive = affine_word_law(model, leaves)
        full = affine_word_law(model, model.sites)
        closed = closed_word_law(model, leaves, h)
        assert naive.character(pivots) == 0 and closed.character(pivots) == (-1)**charged
        boundary = closed.restrict(pivots)
        masses = Counter(boundary.probability(dict(zip(pivots, word))) for word in product((0, 1), repeat=h))
        assert masses == {0: 128, Fraction(1,128): 128}
        max_size = 0
        for size in range(h+1):
            for selection in combinations(leaves, size):
                hull = component_closure(model, selection, h)
                assert (center in hull) == (size >= h//2)
                max_size = max(max_size, len(hull))
                law = closed_word_law(model, selection, h)
                assert same_law(law, full.restrict(law.names))
                assert shared_incidents(model, hull) <= h*len(hull)//4
        records.append((len(model.rows), max_size, len(closed.names), len(closed.moves), closed.character(pivots)))
    return records


def extend_pins(model, pinned):
    names = scope_names(model, model.sites)
    bit = {v: 1 << i for i, v in enumerate(names)}
    eqs = [(sum(bit[abs(v)] for v in row), phase(row)) for row in model.rows]
    eqs.extend((bit[v], value) for v, value in pinned.items())
    solution, _ = solve_equations(eqs, len(names))
    return {v: int(bool(solution & bit[v])) for v in names}


def native_site_value(row, physical_name, raw):
    u, v = row[:2]
    bit = (raw[abs(u)] == (u > 0)) or (raw[abs(v)] == (v > 0))
    return int(bit) ^ (physical_name < 0)


def native_pair_expectation(law, sites):
    names = {abs(v) for row, _ in sites for v in row[:2]}
    reduced = law.restrict(names)
    total = 0
    for selected in product((0,1), repeat=len(reduced.moves)):
        word = reduced.origin
        for flag, change in zip(selected, reduced.moves):
            if flag:
                word ^= change
        raw = {v: (word >> i) & 1 for i, v in enumerate(reduced.names)}
        total += (-1)**sum(native_site_value(row, label, raw) for row, label in sites)
    return Fraction(total, 1 << len(reduced.moves))


def exact_psd(matrix):
    """Rational Schur complements; zero diagonal at a semidefinite remainder forces a zero row."""
    current = [list(map(Fraction, row)) for row in matrix]
    rank = 0
    while current:
        diagonal = current[0][0]
        assert diagonal >= 0
        if diagonal == 0:
            assert not any(current[0])
            current = [row[1:] for row in current[1:]]
            continue
        current = [[current[i][j]-current[i][0]*current[0][j]/diagonal for j in range(1,len(current))]
                   for i in range(1,len(current))]
        rank += 1
    return rank


def hidden_physical(rng):
    base = one_cycle(8, True)
    records = []
    for decorated in (False, True):
        physical = [row for block in print_native(base.rows, decorated)[2] for row in block]
        hidden, _ = transformed(physical, rng)
        source, native_type, mapping = recover_printed_junctions(hidden)
        model = model_from_rows(source)
        center = max(model.sites, key=lambda c: len(model.sites[c]))
        pivots = set(model.interaction[center])
        leaves = {next(c for c in model.interaction[p] if c != center) for p in pivots}
        law = closed_word_law(model, leaves, 8)
        sign = law.character(pivots)
        assert abs(sign) == 1
        # The second path bit is the OR of the row's first two literal truths at the fixed zero anchor.
        anchor = max(scope_names(model, model.sites))+1
        stride, segment = (13,4) if native_type else (10,3)
        owner = {v: c for c, vs in model.sites.items() for v in vs}
        readouts = {}
        for i, row in enumerate(source):
            c = owner[next(abs(v) for v in row if abs(v) not in model.pivots)]
            if c == center or c in leaves:
                readouts.setdefault(c, (row,mapping[anchor+1+i*stride+segment]))
        selected_sites = list(sorted(readouts.items()))[:7]
        whole = affine_word_law(model, model.sites)
        indexed = [([],set())]+[([site],{c}) for c, site in selected_sites]
        gram = []
        for left, a in indexed:
            line = []
            for right, b in indexed:
                local = closed_word_law(model, a | b, 8)
                value = native_pair_expectation(local, left+right)
                assert value == native_pair_expectation(whole, left+right)
                line.append(value)
            gram.append(line)
        rank = exact_psd(gram)
        assert rank > 1 and any(x.denominator > 1 for line in gram for x in line)
        for _ in range(4):
            pins = law.sample(rng)
            assert (-1)**sum(pins[p] for p in pivots) == sign
            raw = extend_pins(model, pins)
            output = _physical_word(hidden, source, native_type, mapping, raw, 0)
            assert literal_score(hidden, output) == 0
            for _, (row, label) in selected_sites:
                assert native_site_value(row, label, raw) == output[abs(label)]
        records.append((len(hidden), len(output), len(law.names), len(law.moves), sign, rank))
    return records


def projective_incidence(q):
    """Points and lines in the projective plane over a prime field."""
    entries = [(1, x, y) for x, y in product(range(q), repeat=2)]+[(0, 1, x) for x in range(q)]+[(0, 0, 1)]
    graph = nx.Graph()
    for i, point in enumerate(entries):
        for j, line in enumerate(entries, len(entries)):
            if sum(x*y for x, y in zip(point, line)) % q == 0:
                graph.add_edge(i, j)
    return graph


def signed_cut_value(graph, edge_labels, charges, support, cap):
    """Independent parity check on the projected charge graph, using propagation across every edge."""
    root = next(iter(graph))
    side = {root: 0}
    todo = [root]
    while todo:
        v = todo.pop()
        for w in graph[v]:
            value = side[v] ^ (edge_labels[frozenset((v, w))] in support)
            if w in side:
                if side[w] != value:
                    return 0
            else:
                side[w] = value
                todo.append(w)
    small = {v for v in side if side[v]}
    if 2*len(small) > len(graph):
        small = set(graph)-small
    return (-1)**sum(charges[v] for v in small) if len(small) <= cap else 0


def charged_gram(rng):
    graph = projective_incidence(7)
    assert nx.girth(graph) == 6 and set(dict(graph.degree).values()) == {8}
    rows, core = attach_charged_cycles(star(15).rows, graph, 15)
    model = model_from_rows(rows)
    labels = sorted({abs(p) for p, _, _ in core})
    edge_labels = {frozenset(e): p for e, p in zip(graph.edges, labels, strict=True)}
    owner = {v: c for c, vs in model.sites.items() for v in vs}
    centers, charges = {}, {}
    for j, u in enumerate(sorted(graph)):
        section = core[8*j:8*j+8]
        centers[u] = owner[section[0][1]]
        charges[u] = sum(map(phase, section)) % 2
    assert sum(charges.values()) % 2 == 1
    first = next(iter(graph))
    vertices = [first]+list(graph[first])
    indexes = [(frozenset(), frozenset())]
    labels_at = {}
    for u in graph:
        labels_at[u] = frozenset(edge_labels[frozenset((u, v))] for v in graph[u])
    for u in vertices:
        incident = labels_at[u]
        edge = frozenset([min(incident)])
        scope = frozenset([centers[u]])
        indexes.extend(((incident, scope), (edge, scope), (incident ^ edge, scope)))
    for _ in range(12):
        u, v = rng.sample(sorted(graph), 2)
        indexes.append((labels_at[u] ^ labels_at[v], frozenset((centers[u], centers[v]))))
    laws, matrix = {}, []
    for left, lc in indexes:
        row = []
        for right, rc in indexes:
            selection = lc | rc
            if selection not in laws:
                laws[selection] = closed_word_law(model, selection, 8)
            support = left ^ right
            value = laws[selection].character(support)
            assert value == signed_cut_value(graph, edge_labels, charges, support, 8)
            row.append(value)
        matrix.append(row)
    classes = []
    while len(set().union(*classes)) < len(matrix):
        used = set().union(*classes)
        i = next(j for j in range(len(matrix)) if j not in used)
        block = {j for j, entry in enumerate(matrix[i]) if entry}
        assert not (used & block)
        for j in block:
            for k in range(len(matrix)):
                assert matrix[j][k] == (matrix[i][j]*matrix[i][k] if k in block else 0)
        classes.append(block)
    values = Counter(v for row in matrix for v in row)
    assert min(values.values()) > 0 and set(values) == {-1, 0, 1}
    # A single degree-thirty pivot contributes fifteen disjoint shadow edges on its thirty neighbors.
    neighbors = set(model.interaction[labels[0]])
    assert len(neighbors) == shared_incidents(model, neighbors) == 30
    for size in range(2, 25):
        selected = set(rng.sample(sorted(centers.values()), size))
        counts = Counter(p for c in selected for p in model.interaction[c])
        shadow = nx.Graph()
        for p in counts:
            incident = sorted(selected & model.interaction[p].keys())
            shadow.add_edges_from(zip(incident[::2],incident[1::2]))
        shared = shared_incidents(model, selected)
        assert shared <= 3*shadow.number_of_edges() and nx.girth(shadow) > 4
        assert max(0,shared-3*size)**2 <= 9*size**3
    return len(graph), len(rows), len(matrix), len(laws), len(classes), dict(values)


def geometry():
    model = cycle_clique(3, False, 15)
    active = sorted(c for c in model.sites if len(model.sites[c]) == 3)
    a, b, c = active[:3]
    labels = [next(iter(model.interaction[u].keys() & model.interaction[v].keys())) for u, v in ((a,b),(b,c),(a,c))]
    layout = BankPlacement(model, 2, 3)
    for i, p in enumerate(labels):
        entries = layout.entries(p, [(0,i,i)]*30)
        assert layout.rejection(entries, PlacementBounds(30,4)) is None
        if i == 2:
            assert layout.rejection(entries, PlacementBounds(30,4,4)) == "short component path"
            shifted = [(int(node == c),i,i) for node, _, _, _ in layout.stars[p]]
            entries = layout.entries(p, shifted)
        assert layout.rejection(entries, PlacementBounds(30,4,4)) is None
        layout.add(entries)
    assert nx.is_forest(layout.bank_incidence)
    # The dense K4 fixture is outside the sparse premise; a two-factor closure really can fail.
    twisted = cycle_clique(3, True, 15)
    selected = sorted(c for c in twisted.sites if len(twisted.sites[c]) == 3)[:2]
    assert len(component_closure(twisted, selected, 3)) == 4
    try:
        closed_word_law(twisted, selected, 3)
    except ValueError as err:
        assert "inconsistent" in str(err)
    else:
        raise AssertionError("a dense charged closure was accepted")
    r, q, m, keep, bounds = component_scales(1 << 256, 15, 32, 100, 20, Fraction(1,32768), power=3)
    assert 0 < keep < m and bounds.factor_distance == 12 and bounds.distance >= 5
    growing = component_scales(1 << 65536, 15, 32, 100, 20, Fraction(1,32768))
    assert growing[-1].factor_distance == 16 and growing[0]*growing[1] < 1 << 65536
    return len(layout.rows), len(selected), bounds.factor_distance, r.bit_length(), q.bit_length()


def two_slot_girth():
    """Count a dense, pair-separated thirty-slot layout from its finite-field and interior formulas."""
    R, q = 1087, 33
    assert all(R%i for i in range(2, isqrt(R)+1))
    # The sampled pivots are all affine lines (a,b). Slot j takes bank a+jb and internal pair divmod(b,q).
    interior = nx.Graph()
    for b in range(R):
        x, y = divmod(b, q)
        interior.add_edge(x, q+y)
    assert nx.is_connected(interior) and nx.girth(interior) == 4 and len(interior) == 2*q
    # Three noncollinear banks at distinct slots share one distinct pivot per pair.
    def line(left, right):
        (j, x), (k, y) = left, right
        b = (y-x)*pow(k-j,-1,R) % R
        return (x-j*b) % R, b
    points = [(0,0),(1,0),(2,1)]
    lines = {line(x,y) for x,y in combinations(points, 2)}
    assert len(lines) == 3 and len({(a,b) for a,b in lines if all((a+j*b)%R==x for j,x in points)}) == 0
    density = Fraction(R,q)
    ell, k = 1, 1  # exterior girth four, whole-component incidence girth six
    assert density >= 32 and (density/8-1)**((ell+1)*(k+1)-1) <= 4*R*q
    return R**2, str(density), nx.girth(interior), 6


if __name__ == "__main__":
    rng = Random(727912)
    print("Every subset of a signed central-cycle boundary", hidden_center(), flush=True)
    print("Both hidden physical completions of closure samples", hidden_physical(rng), flush=True)
    print("Globally charged plane, exact Gram blocks and entries", charged_gram(rng), flush=True)
    print("Factor-distance repair and failed dense closure", geometry(), flush=True)
    print("Dense thirty-slot design, endpoint density and both girths", two_slot_girth(), flush=True)
