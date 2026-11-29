"""Check signed overlap reductions, pair-matching witnesses and physical projective activities."""

from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from random import Random

import networkx as nx

from average_and_pointwise_projective_support import registered_prime
from check_deleting_columns_from_signed_exact_cover import mixed_print
from check_input_pivots_for_projective_witness_tensors import literal_test, scramble
from check_planar_faces_of_projective_exact_cover import accepts, reference_score
from counting_witnesses_from_prime_field_scores import padding_score
from matching_signed_exact_cover_components import (
    OverlapReduction, matching_core_score, matching_core_word, matching_padded_score,
    matching_padded_word, reduced_print,
)
from signed_degree_factor_prediction import UnsupportedPackets
from typical_projective_scores_of_three_cnf import ternary_padded_formula


def check_bijection(rows, size):
    source = {w for w in range(1 << size) if accepts(rows, w)}
    model = OverlapReduction(iter(rows), size)
    lifted = []
    if model.rows is not None:
        scopes = [set(map(abs, row)) for row in model.rows]
        assert all(len(s) == 3 for s in scopes)
        assert all(len(a & b) <= 1 for a, b in combinations(scopes, 2))
        roots = sorted({v for v, _ in model.mapping.values()}-{0})
        for bits in product((0, 1), repeat=len(roots)):
            values = dict(zip(roots, bits))
            values[0] = 0
            if all(sum(values[abs(v)] == (v > 0) for v in row) == 1 for row in model.rows):
                lifted.append(sum((values[v] ^ f) << (j-1)
                                  for j, (v, f) in model.mapping.items() if j))
    assert len(lifted) == len(source) and set(lifted) == source
    return len(source)


def reduction_controls(rng):
    # Every relative sign and overlap order, including coincident triples.
    counts = Counter()
    for tail in ((1, 2, 3), (2, 1, 4)):
        for flips in product((1, -1), repeat=6):
            rows = [tuple(x*f for x, f in zip(row, signs))
                    for row, signs in zip(((1, 2, 3), tail), (flips[:3], flips[3:]))]
            counts[check_bijection(rows, max(tail))] += 1
    hidden = [(1, 2, 3), (1, 2, 4), (3, 5, 6), (4, 5, 7)]
    assert check_bijection(hidden, 7) == 5
    assert len(OverlapReduction(hidden, 7).rows) == 2
    for _ in range(500):
        size = rng.randint(1, 7)
        rows = [tuple(rng.choice((1, -1))*rng.randint(1, size) for _ in range(rng.randint(1, 3)))
                for _ in range(rng.randrange(10))]
        check_bijection(rows, size)
    return sorted(counts.items())


def free_and_pinned(rng):
    # The first row pins x1=0,x2=1. The next leaves x3 free and pins x4=0.
    rows = [(1, 1, 2), (3, -3, 4), (5, 6, 7), (5, 6, 8)]
    source = source_words(rows)
    assert len(source) == 6
    core, fields = mixed_print(rows)
    names = range(1, len(fields)+1)
    for _ in range(24):
        pairs = {v: rng.choice(((0, 1), (1, 0), (1, 1), (1, 4), (2, 3))) for v in names}
        signed, labels, acts, _ = scramble(core, names, pairs, rng)
        order = sorted(labels.values())
        assert literal_test(signed, matching_core_word(signed, order))
        assert matching_core_score(signed, order, acts, 5) == reference_score(fields, pairs, source, 5)
    return len(source)


def panelize(port_rows):
    """Three source literals occupy opposite positions from three new private variables."""
    last = max(abs(v) for row in port_rows for v in row)
    rows, private = [], []
    for ports in port_rows:
        inside = (last+1, last+2, last+3)
        last += 3
        ring = [v for pair in zip(inside, ports) for v in pair]
        rows.extend(tuple(ring[(j+t) % 6] for t in range(3)) for j in range(6))
        private.append(inside)
    return rows, private


def source_words(port_rows):
    names = max(abs(v) for row in port_rows for v in row)
    return {w for w in range(1 << names) if accepts(port_rows, w)}


def panel_words(port_rows, private):
    extended = set()
    for word in source_words(port_rows):
        full = word
        for ports, inside in zip(port_rows, private):
            opposite = ports[1:] + ports[:1]
            for p, v in zip(opposite, inside):
                full |= int(((word >> (abs(p)-1)) & 1) == (p > 0)) << (v-1)
        extended.add(full)
    return extended


def graph_ports(graph):
    edge_ids = {tuple(sorted(e)): i for i, e in enumerate(sorted(tuple(sorted(e)) for e in graph.edges), 1)}
    return [tuple(edge_ids[tuple(sorted((u, v)))] for v in sorted(graph[u])) for u in sorted(graph)]


def grid(side):
    """Replace every grid cell by a four-cycle and close the exposed ports with an outer cycle."""
    graph = nx.Graph()
    for i, j in product(range(side), repeat=2):
        nx.add_cycle(graph, [(i, j, d) for d in range(4)])
        if i:
            graph.add_edge((i, j, 0), (i-1, j, 2))
        if j:
            graph.add_edge((i, j, 3), (i, j-1, 1))
    boundary = ([(0, j, 0) for j in range(side)] + [(i, side-1, 1) for i in range(side)]
                + [(side-1, j, 2) for j in reversed(range(side))]
                + [(i, 0, 3) for i in reversed(range(side))])
    cap = [(side, i, 4) for i in range(len(boundary))]
    nx.add_cycle(graph, cap)
    graph.add_edges_from(zip(boundary, cap))
    assert nx.check_planarity(graph)[0] and set(dict(graph.degree).values()) == {3}
    return nx.convert_node_labels_to_integers(graph)


def odd_fragments(side):
    result = nx.Graph()
    center = 0
    result.add_node(center)
    for shape in (grid(side), nx.complete_graph(4), nx.complete_graph(4)):
        shape = nx.convert_node_labels_to_integers(shape, first_label=len(result))
        a, b = next(iter(shape.edges))
        midpoint = max(shape)+1
        shape.remove_edge(a, b)
        shape.add_edges_from(((a, midpoint), (midpoint, b)))
        result.update(shape)
        result.add_edge(center, midpoint)
    assert nx.check_planarity(result)[0] and set(dict(result.degree).values()) == {3}
    return result


def perfect_count(graph):
    """Independent integer reference, branching on which neighbor matches the first vertex."""
    neighbors = tuple(sum(1 << w for w in graph[v]) for v in range(len(graph)))

    @lru_cache(None)
    def count(mask):
        if not mask:
            return 1
        left = mask & -mask
        choices = neighbors[left.bit_length()-1] & mask
        answer = 0
        while choices:
            right = choices & -choices
            choices ^= right
            answer += count(mask ^ left ^ right)
        return answer
    return count((1 << len(graph))-1)


def physical_core(port_rows, rng, field_tests=0):
    rows, private = panelize(port_rows)
    core, fields = mixed_print(rows)
    names = range(1, len(fields)+1)
    prime = 101
    source = panel_words(port_rows, private) if field_tests else None
    scores = []
    for i in range(max(1, field_tests)):
        pairs = {v: (rng.randrange(prime), rng.randrange(prime)) if i > 1 else (1, 1) for v in names}
        if i == 1 and source:
            # Keep all point coordinates nonzero and cause exact field cancellation.
            for j, col in enumerate(fields, 1):
                n1 = sum((w >> (col-1)) & 1 for w in source) if col else 0
                if n1 and n1 < len(source):
                    pairs[j] = (n1, (n1-len(source)) % prime)
                    break
        signed, labels, acts, _ = scramble(core, names, pairs, rng)
        order = sorted(labels.values())
        model, _ = reduced_print(signed, order)
        assert len(model.rows) == len(port_rows)
        incidences = Counter(abs(v) for row in model.rows for v in row)
        occurrence = max(incidences.values())
        if occurrence > 2:
            for operation in (lambda: matching_core_word(signed, order),
                              lambda: matching_core_score(signed, order, acts, prime)):
                try:
                    operation()
                except UnsupportedPackets:
                    continue
                raise AssertionError("the three-way source escaped recognition")
            return occurrence, None, []
        word = matching_core_word(signed, order)
        if word is not None:
            assert word.keys() == set(order) and literal_test(signed, word)
        if source is not None:
            assert bool(source) == (word is not None) and all(accepts(rows, w) for w in source)
            want = reference_score(fields, pairs, source, prime)
            assert matching_core_score(signed, order, acts, prime) == want
            scores.append(want)
    return len(fields), word is not None, scores


def panel_controls(rng):
    base = graph_ports(nx.complete_graph(4))
    cases = Counter()
    for flips in range(16):
        ports = list(base)
        for i, j in enumerate((0, 1, 2, 1)):
            if flips >> i & 1:
                row = list(ports[i])
                row[j] = -row[j]
                ports[i] = tuple(row)
        _, feasible, scores = physical_core(ports, rng, 4)
        cases[feasible] += 1
        assert scores[0] == len(source_words(ports))
        if not flips:
            assert scores[:2] == [3, 0]
    sizes = []
    for side in (1, 2, 4, 6):
        shape = grid(side)
        ports = graph_ports(shape)
        rows, private = panelize(ports)
        for i, inside in enumerate(private):
            minor = [{abs(v) for v in rows[6*i+j]} & set(inside) for j in (0, 2, 4)]
            assert all(len(s) == 2 for s in minor) and len(set(map(frozenset, minor))) == 3
        assert 2*len(nx.max_weight_matching(shape, maxcardinality=True)) == len(shape)
        assert physical_core(ports, rng)[1]
        damaged = [(-ports[0][0], *ports[0][1:]), *ports[1:]]
        assert not physical_core(damaged, rng)[1]
        count = None
        if side <= 2:
            count = perfect_count(shape)
            assert count >= 2**(side*side+1)
            core, fields = mixed_print(rows)
            acts = dict.fromkeys(range(1, len(fields)+1), (1, 1))
            assert matching_core_score(core, acts, acts, 1009) == count % 1009
        sizes.append((side, len(shape), count))
    shape = odd_fragments(3)
    assert 2*len(nx.max_weight_matching(shape, maxcardinality=True)) < len(shape)
    assert not physical_core(graph_ports(shape), rng)[1]
    ports = graph_ports(nx.complete_bipartite_graph(3, 3))
    core, fields = mixed_print(panelize(ports)[0])
    acts = dict.fromkeys(range(1, len(fields)+1), (1, 1))
    assert literal_test(core, matching_core_word(core, acts))
    try:
        matching_core_score(core, acts, acts, 101)
    except UnsupportedPackets:
        pass
    else:
        raise AssertionError("nonplanar paired graph admitted a planar score")
    return sorted(cases.items()), sizes, len(shape)


def three_way(rng):
    fano = [tuple((i+j) % 7+1 for j in (0, 1, 3)) for i in range(7)]
    latin = [(i+1, j+4, (i+j) % 3+7) for i, j in product(range(3), repeat=2)]
    result = []
    for source in (fano, latin):
        rows, inside = panelize(source)
        covers = panel_words(source, inside)
        assert all(accepts(rows, w) for w in covers)
        model = OverlapReduction(rows, max(inside[-1]))
        assert all(c == 3 for c in Counter(abs(v) for r in model.rows for v in r).values())
        assert len(covers) == check_bijection(source, len(source))
        # Independently enumerate all residual variables and decode to the original large panel word.
        roots = sorted({abs(v) for row in model.rows for v in row})
        lifted = set()
        for bits in product((0, 1), repeat=len(roots)):
            w = sum(bit << (r-1) for r, bit in zip(roots, bits))
            if accepts(model.rows, w):
                lifted.add(sum((((w >> (r-1)) & 1) ^ flip) << (col-1)
                               for col, (r, flip) in model.mapping.items() if col))
        assert covers == lifted
        assert physical_core(source, rng, 1)[0] == 3
        result.append((len(source), len(covers)))
    return result


def full_prints(rng):
    positive = [(1, 2, 3), (1, 2, 4), (3, 5, 6), (3, 5, 7)]
    negative = [(1, 2, 3), (-1, -2, 4), (-3, 5, 6), (-3, -5, 7)]
    result = []
    for rows in (positive, negative):
        source = source_words(rows)
        core, fields = mixed_print(rows)
        n = len(fields)
        total, prime = (n+16)**3, registered_prime(n)
        names = range(1, total+1)
        printed = ternary_padded_formula(core, n, total, 1)
        assert max(Counter(abs(v) for row in printed for v in row).values()) == 8
        # A random core activity and an exterior with independent transfer reference.
        pairs = {j: (1, rng.randrange(1, prime)) for j in names}
        signed, labels, acts, signs = scramble(printed, names, pairs, rng)
        order = sorted(labels.values())
        word = matching_padded_word(signed, order)
        assert bool(source) == (word is not None)
        if word is not None:
            assert word.keys() == set(order) and literal_test(signed, word)
        vals = []
        for pin in (False, True):
            if pin:
                # On YES choose a sparse projective axis to force only one side of a finite sum.
                j = fields.index(1)+1
                pairs[j] = (0, 1)
                acts[labels[j]] = pairs[j][::signs[j]]
            ref = reference_score(fields, pairs, source, prime)
            ref = ref*padding_score(prime, [pairs[j] for j in range(n+1, total+1)]) % prime
            got = matching_padded_score(signed, acts, prime)
            assert got == ref
            vals.append(got)
        result.append((total, prime, len(source), vals))
    return result


if __name__ == "__main__":
    rng = Random(300173)
    print("Exhaustive signed two-row word counts and 500 arbitrary systems", reduction_controls(rng), flush=True)
    print("Scrambled K4 twists, planar grid panels and three odd fragments", panel_controls(rng), flush=True)
    print("Linear source rows at three occurrences and cover counts", three_way(rng), flush=True)
    print("Full physical scores and recovered witnesses", full_prints(rng), flush=True)
    print("Cofacial residual ports with free and pinned coordinates", free_and_pinned(rng), flush=True)
