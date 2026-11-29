"""Exact local OXR laws, explicit feasible Grams, and a scored balanced-source constructor."""

from collections import defaultdict
from fractions import Fraction

import networkx as nx

from active_pivot_cut_certificate import propagate
from exterior_pair_waves_before_pivot_repair import role_rows
from gaussian_witnesses_on_signed_ordinary_triples import loss
from recovering_signed_five_row_paths import recover_printed_junctions
from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word


def opposition(a, b):
    return 1 ^ (a < 0) ^ (b < 0)


def local_law(row, bias, inner):
    """Couple a raw pivot and two complementary-symmetric exterior bits at minimum OXR defect."""
    p, a, b = row
    bias, inner = Fraction(bias), Fraction(inner)
    if max(abs(bias), abs(inner)) > 1:
        raise ValueError("unit bias and correlation bounds are required")
    active = (1 + (-bias if p < 0 else bias)) / 2
    target = opposition(a, b)
    mass = (1 + (-inner if target else inner)) / 2
    matched = min(active, mass)
    law = {}
    for x in (0, 1):
        for y in (0, 1):
            good = (x ^ y) == target
            total = mass if good else 1 - mass
            assigned = matched if good else active - matched
            law[int(p < 0), x, y] = assigned / 2
            law[int(p > 0), x, y] = (total - assigned) / 2
    return law


class AxisGram:
    """The vector at a site is a signed coordinate axis."""
    def __init__(self, graph):
        self.axes = {}
        for component in nx.connected_components(graph):
            edges = [(u, v, data["bit"]) for u, v, data in graph.subgraph(component).edges(data=True)]
            bits = propagate(component, edges)
            if bits is None:
                raise ValueError("the proposed signed component is inconsistent")
            root = min(component)
            self.axes.update({u: (root, bit) for u, bit in bits.items()})

    def inner(self, u, v):
        a, x = self.axes[u]
        b, y = self.axes[v]
        return (1 - 2*(x ^ y)) if a == b else 0

    def draw(self, rng):
        bits = {root: rng.getrandbits(1) for root in sorted({v for v, _ in self.axes.values()})}
        return {v: bits[root] ^ offset for v, (root, offset) in self.axes.items()}


def exterior_graph(groups):
    graph = nx.Graph()
    for rows in groups.values():
        for _, a, b in rows:
            u, v = abs(a), abs(b)
            if graph.has_edge(u, v):
                raise ValueError("the exterior pair support must be simple")
            graph.add_edge(u, v, bit=opposition(a, b))
    return graph


def block_gram(groups):
    graph = exterior_graph(groups)
    selected = nx.Graph()
    selected.add_nodes_from(graph)
    for block in nx.biconnected_component_edges(graph):
        edges = [(u, v, graph[u][v]["bit"]) for u, v in block]
        sites = {u for edge in edges for u in edge[:2]}
        if propagate(sites, edges) is not None:
            selected.add_edges_from((u, v, {"bit": bit}) for u, v, bit in edges)
    return AxisGram(selected)


def conditioned_gram(groups, pins):
    """Uniform odd-row transcript on a forest of pinned pivot stars."""
    if any(p not in groups or z not in (0, 1) for p, z in pins.items()):
        raise ValueError("invalid pivot pin")
    equations = nx.Graph()
    equations.add_nodes_from(abs(v) for rows in groups.values() for _, a, b in rows for v in (a, b))
    for p, value in pins.items():
        for signed_p, a, b in groups[p]:
            bit = opposition(a, b) ^ value ^ (signed_p < 0)
            u, v = abs(a), abs(b)
            if equations.has_edge(u, v) and equations[u][v]["bit"] != bit:
                raise ValueError("two pinned rows contradict")
            equations.add_edge(u, v, bit=bit)
    gram = AxisGram(equations)
    if any(gram.inner(abs(a), abs(b)) for p, rows in groups.items() if p not in pins
           for _, a, b in rows):
        raise ValueError("an unpinned row already joins correlated exterior sites")
    return {p: 1 - 2*pins[p] if p in pins else 0 for p in groups}, gram


def mixed_entry(groups, pivot_set, i, j):
    """Compute L(Z^U X_i X_j) from the signed rows of U in the forest window."""
    pivot_set = frozenset(pivot_set)
    if i == j or not pivot_set:
        return int(i == j and not pivot_set)
    graph = nx.Graph()
    for p in pivot_set:
        for signed_p, a, b in groups[p]:
            graph.add_edge(abs(a), abs(b), pivot=p, bit=opposition(a, b) ^ (signed_p < 0))
    if i not in graph or j not in graph:
        return 0
    try:
        path = nx.shortest_path(graph, i, j)
    except nx.NetworkXNoPath:
        return 0
    path_edges = [graph[u][v] for u, v in zip(path, path[1:])]
    if {edge["pivot"] for edge in path_edges} != pivot_set or len(path_edges) != len(pivot_set):
        return 0
    return 1 - 2*(sum(edge["bit"] for edge in path_edges) % 2)


def choose_biases(groups, gram):
    """Select a feasible endpoint at each pivot, then break ties by the priced active edges."""
    biases = {}
    orientation = {}
    for p, rows in groups.items():
        sides = [[], []]
        for signed_p, a, b in rows:
            correlation = gram.inner(abs(a), abs(b))
            sides[signed_p < 0].append((-1 if opposition(a, b) else 1) * correlation)
        upper, negative_lower = (min(side) for side in sides)
        if upper < -negative_lower:
            raise ValueError("Gram gives incompatible positive and negative bias requirements")
        choice = max((0, 1), key=lambda z: (min(sides[z]), sum(sides[z])))
        orientation[p] = choice
        biases[p] = -negative_lower if choice else upper
    return biases, orientation


def axis_word(rows, groups, gram, orientation):
    """Derandomize independent axis signs at a fixed named pivot orientation."""
    incident = defaultdict(list)
    requirements = []
    for p, group in groups.items():
        for signed_p, a, b in group:
            if orientation[p] != (signed_p < 0):
                continue
            roots = {}
            for literal in (a, b):
                root, offset = gram.axes[abs(literal)]
                needed = int(literal < 0) ^ offset
                if root in roots and roots[root] != needed:
                    break
                roots[root] = needed
            else:
                requirements.append(roots)
                for root in roots:
                    incident[root].append(roots)
    bits = {}

    def expected_quarters(req):
        if any(bits[root] != bit for root, bit in req.items() if root in bits):
            return 0
        return 4 >> sum(root not in bits for root in req)

    budget = sum(map(expected_quarters, requirements))
    for root in sorted({v for v, _ in gram.axes.values()}):
        bits[root] = 0
        zero = sum(map(expected_quarters, incident[root]))
        bits[root] = 1
        one = sum(map(expected_quarters, incident[root]))
        bits[root] = int(one < zero)
    word = orientation | {v: bits[root] ^ offset for v, (root, offset) in gram.axes.items()}
    old_loss = loss(rows, word)
    if 4 * old_loss > budget:
        raise ArithmeticError("the signed component word exceeded its exact mean loss")
    return word, old_loss, Fraction(budget, 4)


def block_word(rows, designation=None):
    rows = tuple(tuple(row) for row in rows)
    groups = role_rows(rows, designation)
    gram = block_gram(groups)
    biases, orientation = choose_biases(groups, gram)
    return (*axis_word(rows, groups, gram, orientation), biases, gram)


def dictionary_word(rows, designation, grams, direction):
    """Optimize a rational linear bias objective over a supplied list of signed-axis Grams."""
    import z3

    rows = tuple(tuple(row) for row in rows)
    groups = role_rows(rows, designation)
    grams = tuple(grams)
    if not grams or set(direction) != set(groups) or any(v not in (-1, 1) for v in direction.values()):
        raise ValueError("supply at least one Gram and one sign per pivot")
    model = z3.Optimize()
    weights = [z3.Real(f"weight_{j}") for j in range(len(grams))]
    biases = {p: z3.Real(f"bias_{p}") for p in groups}
    model.add(sum(weights) == 1, *(w >= 0 for w in weights))
    constraints = set()
    for p, group in groups.items():
        model.add(biases[p] >= -1, biases[p] <= 1)
        for signed_p, a, b in group:
            sign = -1 if opposition(a, b) else 1
            values = tuple(sign * gram.inner(abs(a), abs(b)) for gram in grams)
            constraints.add((signed_p, values))
    for signed_p, values in sorted(constraints):
        rhs = biases[abs(signed_p)] * (1 if signed_p > 0 else -1)
        model.add(sum(w*v for w, v in zip(weights, values)) >= rhs)
    model.maximize(sum(direction[p]*biases[p] for p in groups))
    status = model.check()
    if status == z3.unsat:
        return None
    if status != z3.sat:
        raise ArithmeticError("linear optimizer did not return an optimum")
    solution = model.model()
    shares = [solution.eval(w).as_fraction() for w in weights]
    centers = {p: solution.eval(value).as_fraction() for p, value in biases.items()}
    orientation = {p: int(b < 0 or (b == 0 and direction[p] < 0)) for p, b in centers.items()}
    candidates = [(w, axis_word(rows, groups, gram, orientation))
                  for w, gram in zip(shares, grams) if w]
    quote = sum(w*budget for w, (_, _, budget) in candidates)
    word, spent, _ = min((candidate for _, candidate in candidates), key=lambda record: record[1])
    if spent > quote:
        raise ArithmeticError("mixture decoding exceeded its exact loss budget")
    return word, spent, quote, centers, shares


def block_printed(printed, designated_names=None):
    printed = tuple(tuple(row) for row in printed)
    source, decorated, mapping = recover_printed_junctions(printed)
    designation = None
    if designated_names is not None:
        names = set(map(abs, designated_names))
        designation = {v for v, actual in mapping.items() if abs(actual) in names}
        if len(designation) != len(names):
            raise ValueError("unknown received pivot name")
    raw, count, budget, _, _ = block_word(source, designation)
    return _physical_word(printed, source, decorated, mapping, raw, count), count, budget
