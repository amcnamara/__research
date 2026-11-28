"""Contract rational spin-flip invariant weights on planar faces by a signed Pfaffian."""

from fractions import Fraction as F
from itertools import combinations
from math import isqrt, prod

import networkx as nx

from planar_physical_parity_joins import orient_plane
from selecting_the_planar_fano_boundary_orders import four_orders, minimum_orders


def fourier(values):
    size = len(values)
    if size not in (2, 4, 8, 16) or any(v < 0 for v in values):
        raise ValueError("expected a nonnegative table on one to four spins")
    coefficients = [F(sum(v * (-1) ** ((x & mask).bit_count() % 2) for x, v in enumerate(values)), size)
                    for mask in range(size)]
    if any(c for mask, c in enumerate(coefficients) if mask.bit_count() % 2):
        raise ValueError("face weights must be invariant under a common spin flip")
    return coefficients


def pfaffian_defect(c):
    if len(c) != 16:
        return F(0)
    return c[0] * c[15] - c[3] * c[12] + c[5] * c[10] - c[9] * c[6]


def binary_log_floor(x):
    x = F(x)
    k = x.numerator.bit_length() - x.denominator.bit_length()
    return k - int(x < F(2) ** k)


def spin_values(edge_values, vertices):
    """Expand path edge differences to the original labeled boundary spins."""
    mask = (1 << (vertices - 1)) - 1
    return tuple(edge_values[(x ^ (x >> 1)) & mask] for x in range(1 << vertices))


def difference_values(table):
    """Read a spin-reversal-invariant table as ordered path differences, fixing spin 0 to zero."""
    size = len(table)
    if size < 2 or size & (size - 1):
        raise ValueError("a spin table must have a power-of-two number of entries")
    values = [None] * (size // 2)
    for word in range(0, size, 2):
        if table[word] != table[size - 1 - word]:
            raise ValueError("face weights must be invariant under a common spin flip")
        differences = (word ^ (word >> 1)) & (size // 2 - 1)
        values[differences] = table[word]
    return tuple(values)


def reorder_spin_values(scope, table, chosen_scope):
    """Express a full spin table in a new terminal order, keeping every named spin fixed."""
    if (len(set(scope)) != len(scope) or len(scope) != len(chosen_scope)
            or set(scope) != set(chosen_scope) or len(table) != 1 << len(scope)):
        raise ValueError("the two orders must name the same distinct spin terminals")
    old_positions = {name: i for i, name in enumerate(scope)}
    moves = [old_positions[name] for name in chosen_scope]
    return tuple(table[sum(((word >> new) & 1) << old for new, old in enumerate(moves))]
                 for word in range(len(table)))


def _balance_ratio(values):
    if len(values) != 8 or min(values) <= 0:
        raise ValueError("a four-terminal repair requires eight positive difference weights")
    same = values[0] * values[7] + values[2] * values[5]
    opposite = values[1] * values[6] + values[3] * values[4]
    return F(opposite, same)


def optimal_face_orders(pair_edges, factors):
    """Return compatible scope orders and the minimum product of fourth-power distortions."""
    graph = nx.Graph()
    spin_ids = {}

    def spin_id(name):
        return spin_ids.setdefault(name, len(spin_ids))

    for a, b in pair_edges:
        if a == b:
            raise ValueError("a retained pair needs distinct spin terminals")
        graph.add_edge(spin_id(a), spin_id(b))
    scopes = []
    costs = {}
    for scope, table in factors:
        scope = tuple(scope)
        if not 1 <= len(scope) <= 4 or len(set(scope)) != len(scope) or len(table) != 1 << len(scope):
            raise ValueError("invalid face terminals or table size")
        if min(table) <= 0:
            raise ValueError("face order optimization requires positive spin weights")
        difference_values(table)
        scopes.append(scope)
        # Each occurrence is a separate disk, even when its set of spin names repeats.
        disk = -len(scopes)
        terminals = tuple(spin_id(name) for name in scope)
        graph.add_edges_from((disk, v) for v in terminals)
        if len(scope) == 4:
            costs[disk] = {}
            for order in four_orders(terminals):
                reordered = reorder_spin_values(terminals, table, order)
                ratio = _balance_ratio(difference_values(reordered))
                costs[disk][order] = max(ratio, 1 / ratio)
    if not costs:
        if not nx.check_planarity(graph)[0]:
            raise ValueError("the face incidence graph and retained pairs must be planar")
        return scopes, F(1)
    _, optimum, embedding = minimum_orders(graph, costs, objective="product")
    spin_names = {v: name for name, v in spin_ids.items()}
    orders = [tuple(spin_names[v] for v in embedding.neighbors_cw_order(-i))
              for i in range(1, len(scopes) + 1)]
    return orders, optimum


def lower_fourth_root(ratio, precision):
    """A dyadic lower bound with relative error less than 2^-precision."""
    if type(precision) is not int or precision < 1:
        raise ValueError("the fourth root precision must be a positive bit count")
    exponent = binary_log_floor(ratio) // 4
    unit = F(2) ** (exponent - precision)
    scaled = ratio / unit ** 4
    return isqrt(isqrt(scaled.numerator // scaled.denominator)) * unit


def repair_face(values, precision=24):
    """Return a positive rational Pfaffian table, its error and the optimal fourth power."""
    ratio = _balance_ratio(values)
    scale = lower_fourth_root(ratio, precision)
    correction = ratio / scale ** 4
    weights = []
    for i, v in enumerate(values):
        if (i & 1) == (i >> 2):
            factor = scale * (correction if i & 2 else 1)
        else:
            factor = 1 / scale
        weights.append(v * factor)
    ratios = [F(v, w) for v, w in zip(values, weights)]
    return tuple(weights), max(max(ratios), 1 / min(ratios)), max(ratio, 1 / ratio)


def absolute_pfaffian(rows):
    """Exact skew elimination, choosing a low-degree pivot to avoid dense arithmetic."""
    answer = F(1)
    while rows:
        a = min(rows, key=lambda i: len(rows[i]))
        if not rows[a]:
            return F(0)
        b = min(rows[a], key=lambda i: len(rows[i]))
        pivot = rows[a][b]
        answer *= pivot
        left = rows.pop(a)
        right = rows.pop(b)
        del left[b], right[a]
        for i in left:
            del rows[i][a]
        for j in right:
            del rows[j][b]
        for i, u in left.items():
            for j, v in right.items():
                if i != j:
                    weight = rows[i].get(j, 0) - u * v / pivot
                    if weight:
                        rows[i][j], rows[j][i] = weight, -weight
                    else:
                        rows[i].pop(j, None)
                        rows[j].pop(i, None)
    return abs(answer)


def planar_spin_mass(variables, factors):
    """Sum a product of local tables. A scope gives the terminals in cyclic order."""
    names = tuple(variables)
    if len(set(names)) != len(names):
        raise ValueError("spin names must be distinct")
    # Spin hubs occupy negative IDs. Each local port is covered by its external
    # wire exactly when that incidence has Fourier index zero.
    hubs = {name: -i-1 for i, name in enumerate(names)}
    graph = nx.Graph()
    scale = F(1 << len(names))
    next_id = 0

    def even_ports(weights):
        nonlocal next_id
        n = (len(weights) - 1).bit_length()
        ports = list(range(next_id, next_id+n))
        next_id += n
        graph.add_nodes_from(ports)
        if n <= 3:
            for i, j in combinations(range(n), 2):
                graph.add_edge(ports[i], ports[j], weight=weights[(1 << i) | (1 << j)])
            return ports
        a, b, c, d = ports
        left, right = next_id, next_id+1
        next_id += 2
        graph.add_weighted_edges_from([
            (left, right, 1), (a, left, weights[5]), (b, left, weights[10]),
            (c, right, 1), (d, right, 1), (a, b, weights[3]), (c, d, weights[12]),
            (a, d, weights[9]-weights[5]), (b, c, weights[6]-weights[10]),
        ])
        return ports

    for scope, values in factors:
        if len(set(scope)) != len(scope) or not set(scope) <= hubs.keys() or len(values) != 1 << len(scope):
            raise ValueError("invalid face terminals or table size")
        coeff = fourier(values)
        if not coeff[0]:
            return F(0)
        if pfaffian_defect(coeff):
            raise ValueError("the ordered four-terminal Pfaffian identity fails")
        scale *= coeff[0]
        ports = even_ports([c / coeff[0] for c in coeff])
        graph.add_weighted_edges_from((hubs[v], p, 1) for v, p in zip(scope, ports))

    ok, embedding = nx.check_planarity(graph)
    if not ok:
        raise ValueError("the supplied face gadgets and retained pairs do not fit in one plane embedding")
    for hub in hubs.values():
        if hub not in graph:
            continue
        wire_ends = list(embedding.neighbors_cw_order(hub))
        graph.remove_node(hub)
        # Trivalent parity checks form a path inside the hub disk. For fixed
        # terminal bits their internal wires have exactly one consistent word.
        while len(wire_ends) > 3:
            ports = even_ports((1, 0, 0, 1, 0, 1, 1, 0))
            graph.add_weighted_edges_from([(ports[0], wire_ends[0], 1), (ports[1], wire_ends[1], 1)])
            wire_ends = [ports[2], *wire_ends[2:]]
        parity = [int(mask.bit_count() % 2 == 0) for mask in range(1 << len(wire_ends))]
        ports = even_ports(parity)
        graph.add_weighted_edges_from((p, end, 1) for p, end in zip(ports, wire_ends))

    masses = []
    for nodes in nx.connected_components(graph):
        piece = graph.subgraph(nodes)
        ok, embedding = nx.check_planarity(piece)
        if not ok:
            raise ArithmeticError("the parity expansion did not preserve the embedding")
        vertices = tuple(sorted(nodes))
        index = {v: i for i, v in enumerate(vertices)}
        edges = [(index[a], index[b]) for a, b in piece.edges]
        edge_index = {tuple(sorted(edge)): i for i, edge in enumerate(edges)}
        rotations = [[edge_index[tuple(sorted((index[a], index[b])))] for b in embedding.neighbors_cw_order(a)]
                     for a in vertices]
        tails, _ = orient_plane(rotations, edges)
        rows = {i: {} for i in range(len(vertices))}
        for (a, b), tail in zip(edges, tails):
            weight = F(piece[vertices[a]][vertices[b]]["weight"])
            if weight:
                value = weight if tail == a else -weight
                rows[a][b], rows[b][a] = value, -value
        masses.append(absolute_pfaffian(rows))
    return scale * prod(masses)
