"""Evaluate signed planar parity packets at every activity and test local projective bases."""

from collections import defaultdict, deque
from itertools import combinations, product

import networkx as nx

from average_and_pointwise_projective_support import signed_padded_cores
from input_pivots_for_projective_witness_tensors import signed_padding_factor, signed_quotient
from planar_physical_parity_joins import orient_plane
from signed_degree_factor_prediction import UnsupportedPackets
from toroidal_cold_clause_partition import integer_pfaffian


def plane_matching_sum(graph, prime):
    """Use nonnegative integer lifts to fix the Pfaffian sign before reduction modulo p."""
    total = 1
    for nodes in nx.connected_components(graph):
        piece = graph.subgraph(nodes)
        ok, embedding = nx.check_planarity(piece)
        if not ok:
            raise UnsupportedPackets("the matching graph is nonplanar")
        if len(nodes) % 2:
            return 0
        vertices = sorted(nodes)
        index = {v: i for i, v in enumerate(vertices)}
        edges = [(index[a], index[b]) for a, b in piece.edges]
        ids = {tuple(sorted(edge)): e for e, edge in enumerate(edges)}
        rotations = [[ids[tuple(sorted((index[v], index[w])))] for w in embedding.neighbors_cw_order(v)]
                     for v in vertices]
        tails, _ = orient_plane(rotations, edges)
        matrix = [[0]*len(nodes) for _ in nodes]
        for (i, j), tail in zip(edges, tails):
            weight = piece[vertices[i]][vertices[j]]["weight"] % prime
            signed = weight if i == tail else -weight
            matrix[i][j], matrix[j][i] = signed, -signed
        total = total * abs(integer_pfaffian(matrix)) % prime
    return total


def parity_words(size, parity):
    return [word for word in product((0, 1), repeat=size) if sum(word) % 2 == parity]


def parity_packet_graph(packets, activities):
    """Construct planar matching gadgets for pure parity tables and one cofacial boundary."""
    template, relations = nx.Graph(), []
    occurrences = defaultdict(int)
    boundary_parity = 0
    for scope, forbidden in packets.items():
        allowed = [w for w in product((0, 1), repeat=len(scope)) if w not in forbidden]
        if len({sum(w) % 2 for w in allowed}) != 1:
            raise UnsupportedPackets("a residual packet has mixed parity or is empty")
        packet = (0, len(relations))
        relations.append((scope, allowed))
        boundary_parity ^= sum(allowed[0]) % 2
        for v in scope:
            occurrences[v] += 1
            template.add_edge(packet, (1, v))
    if any(k > 2 for k in occurrences.values()):
        raise UnsupportedPackets("a residual name has more than two incidences")
    hub = (2, 0)
    for v, k in occurrences.items():
        if k == 1:
            template.add_edge((1, v), hub)
    ok, embedding = nx.check_planarity(template)
    if not ok:
        raise UnsupportedPackets("the packet incidence graph with its boundary cap is nonplanar")
    pairs = dict(activities)
    if hub in template:
        boundary = deque(v for _, v in embedding.neighbors_cw_order(hub))
        virtual = -1
        while len(boundary) > 3:
            left, right = boundary.popleft(), boundary.popleft()
            relations.append(((left, right, virtual), parity_words(3, 0)))
            boundary.appendleft(virtual)
            pairs[virtual] = (1, 1)
            virtual -= 1
        relations.append((tuple(boundary), parity_words(len(boundary), boundary_parity)))

    graph, uses = nx.Graph(), defaultdict(list)
    for scope, allowed in relations:
        first = graph.number_of_nodes()
        ports = list(range(first, first+len(scope)))
        graph.add_nodes_from(ports)
        reference = allowed[0]
        for v, port, bit in zip(scope, ports, reference):
            uses[v].append((port, 1 ^ bit))
        for word in allowed[1:]:
            left, right = [p for p, a, b in zip(ports, reference, word) if a != b]
            graph.add_edge(left, right, weight=1)
    for v, ((left, flip), (right, other_flip)) in uses.items():
        absent, present = pairs[v][flip], pairs[v][1 ^ flip]
        middle = graph.number_of_nodes()
        graph.add_edge(left, middle, weight=present)
        if flip == other_flip:
            graph.add_edge(middle, middle+1, weight=absent)
            graph.add_edge(middle+1, right, weight=1)
        else:
            graph.add_edge(middle, right, weight=absent)
    return graph, set(occurrences)


def physical_activity_products(mapping, weights, prime):
    """Combine original named activities under a signed equality readout with root zero fixed."""
    scale, pairs = 1, {}
    for name, (root, flip) in mapping.items():
        pair = weights[name]
        if not root:
            scale = scale*pair[flip] % prime
        else:
            a, b = pairs.get(root, (1, 1))
            pairs[root] = a*pair[flip] % prime, b*pair[1 ^ flip] % prime
    return pairs, scale


def weighted_signed_quotient(rows, names, weights, prime):
    """Recover the residual tables, class activities and the product at fixed physical sites."""
    rows, names = tuple(rows), tuple(names)
    mapping, packets = signed_quotient(rows, names, project_ternary=False)
    if packets is None:
        return None, {}, 0
    pairs, scale = physical_activity_products(mapping, weights, prime)
    return packets, pairs, scale


def planar_table_score(packets, pairs, scale, prime):
    graph, used = parity_packet_graph(packets, pairs)
    for v in pairs.keys()-used:
        scale = scale*sum(pairs[v]) % prime
    return scale*plane_matching_sum(graph, prime) % prime


def planar_core_score(rows, names, weights, prime):
    """Aggregate every physical occurrence and evaluate the actual signed witness tensor."""
    packets, pairs, scale = weighted_signed_quotient(rows, names, weights, prime)
    return 0 if packets is None else planar_table_score(packets, pairs, scale, prime)


def signed_padded_score(rows, weights, prime, core_evaluator):
    """Recover each candidate core and compose a recognized pointwise evaluator with the exterior."""
    rows = tuple(rows)
    for names, core in signed_padded_cores(rows, weights):
        try:
            value = core_evaluator(core, names, weights, prime)
        except UnsupportedPackets:
            continue
        _, outer = signed_padding_factor(rows, names, weights, prime)
        return value*outer % prime
    raise UnsupportedPackets("no registered core split is supported by the pointwise evaluator")


def planar_padded_score(rows, weights, prime):
    """Recover a registered signed core and compute its pointwise residue with the full exterior."""
    return signed_padded_score(rows, weights, prime, planar_core_score)


def projective_points(p):
    return [(1, t) for t in range(p)]+[(0, 1)]


def basis_representatives(p):
    """Left monomial multiplication preserves support parity; take unordered projective rows."""
    return [a+b for a, b in combinations(projective_points(p), 2)]


def parity_signature(matrices, words, p):
    parities = set()
    for output in product((0, 1), repeat=len(matrices)):
        value = 0
        for word in words:
            term = 1
            for matrix, x, y in zip(matrices, word, output):
                term = term*matrix[2*y+x] % p
            value += term
        if value % p:
            parities.add(sum(output) % 2)
    return len(parities) <= 1


def transformed_edge_parity(a, b, weights, p):
    """Evaluate A^(-T) diag(weights) B^(-1), ignoring the invertible determinant scalars."""
    ai = (a[3], -a[1], -a[2], a[0])
    bi = (b[3], -b[1], -b[2], b[0])
    u, v = weights
    value = [(ai[i]*u*bi[j]+ai[2+i]*v*bi[2+j]) % p for i, j in product((0, 1), repeat=2)]
    return value[0] == value[3] == 0 or value[1] == value[2] == 0
