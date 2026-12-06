"""Check the parity equations left after eliminating missing rays of binary normal planes."""

from collections import Counter, defaultdict
from itertools import combinations, product
from random import Random

import networkx as nx

from binary_fork_projection_on_numbered_sat import ForkFormula, fork_formula
from binary_low_services_on_numbered_sat import BinaryLowSource
from check_minimum_normal_coordinates_on_numbered_sat_rings import tetra_records
from encoding_five_occurrence_sat_in_two_and_three_clause_scopes import literal_row
from forest_phase_characters import basis
from implication_pair_selection import solve_binary
from minimum_normal_coordinates_on_signed_fork_rings import (
    binary_word_on_image, normal_dictionary, priced_fork_word, read_domains, short_plane_relations,
)
from rank_one_intertwiner_groups import combine, kernel
from signed_parity_rings_with_ternary_fork_requests import guarded_request_rings


def residual_rank(holes):
    points = sorted({v for h in holes for v in h})
    at = {v: i for i, v in enumerate(points)}
    triangles = {sum(1 << at[v] for v in h) for h in holes}
    return len(points) - len(basis(points)) - len(basis(triangles))


def dictionary_checks():
    planes = sorted({tuple(sorted((a, b, a ^ b))) for a, b in combinations(range(1, 8), 2)})
    checked = 0
    for size in range(8):
        for taken in combinations(planes, size):
            holes = [dict.fromkeys(plane, 0) for plane in taken]
            active = sorted({v for hole in holes for v in hole})
            rank = len(basis(active))
            residual = residual_rank(holes)
            d = len(normal_dictionary(holes, 7)) - rank
            h = len(normal_dictionary(holes, 7, fixed_basis=True)) - rank
            assert residual <= d <= h <= 3*d-2*residual
            for k in range(rank, len(active)+1):
                for axes in combinations(active, k):
                    if any(len(set(axes).intersection(hole)) < 2 for hole in holes):
                        continue
                    short = short_plane_relations(holes, axes)
                    assert k-rank-len(short) == residual
                    assert all(2 < v.bit_count() <= 4 and not combine(axes, v) for v in short)
                    checked += 1
    return checked


def pinned_controls():
    # Isolate two disjoint triangle relations. Include independent extra coordinates so the
    # pin enumeration is cheaper than searching all pairs or triples of closure generators.
    rng = Random(301732)
    core_axes = [1, 2, 3, 4, 8, 12]
    axes = core_axes + [1 << i for i in range(4, 32)]
    short = [0b000111, 0b111000]
    # In the second family add one independent parity of four. Its rank is still charged
    # after all six short-relation sites have been fixed.
    extra = [sum(1 << i for i in (4, 5, 6))]  # on three existing outside axes
    cases = 0
    for remaining in (0, 1):
        columns = axes + extra[:remaining]
        relevant = [*range(9), *([len(axes)] if remaining else [])]
        images = {sum(((value & columns[i]).bit_count() % 2) << i for i in relevant)
                  for value in range(128)}
        models = misses = invalid_plain = 0
        for _ in range(160):
            clauses = [tuple((1+i)*rng.choice((-1, 1)) for i in rng.sample(relevant, 2))
                       for _ in range(rng.randrange(4, 15))]
            target = {word for word in images if all(any(bool(word & (1 << (abs(x)-1))) == (x > 0)
                                                       for x in pair) for pair in clauses)}
            answer = binary_word_on_image(columns, clauses, short, residual_limit=remaining)
            projection = sum(1 << i for i in relevant)
            assert (not target and answer is None) or (answer is not None and answer & projection in target)
            models += bool(target)
            misses += not target
            plain = solve_binary(len(columns), clauses)
            if plain is not None:
                plain_word = sum(1 << (i-1) for i in plain)
                invalid_plain += (plain_word & projection) not in images
            cases += 1
        assert min(models, misses, invalid_plain) > 0
    try:
        binary_word_on_image(axes + extra, [], short, residual_limit=0)
    except ValueError:
        return cases
    raise AssertionError("an uncharged long relation was admitted")


def coloring_program(graph):
    """Two binary flows on a supplied loopless bridgeless cubic graph, with one extra pad."""
    edges = (sorted((min(v, w), max(v, w), key) for v, w, key in graph.edges(keys=True))
             if graph.is_multigraph() else sorted(tuple(sorted(e)) for e in graph.edges()))
    assert all(d == 3 for _, d in graph.degree()) and not list(nx.bridges(graph))
    coords = {e: (3*i+1, 3*i+2, 3*i+3) for i, e in enumerate(edges)}
    at = defaultdict(list)
    for e, ports in coords.items():
        v, w = e[:2]
        if v == w:
            raise ValueError("a loop has no proper three-edge vertex scope")
        at[v].append((w, e, ports))
        at[w].append((v, e, ports))
    pad = 3*len(edges)+1
    planes = list(coords.values())
    for v in sorted(graph):
        incident = [ports for _, _, ports in sorted(at[v])]
        planes.extend(tuple(ports[j] for ports in incident) for j in (0, 1))
    body = []
    for a, b, c in planes:
        body.extend(literal_row((a, b, c), h) for h in (1, 2, 4, 7))
        body.extend(literal_row((a, b, pad), h) for h in (0, 4))
    return pad, body, coords


def graph_checks():
    joined = nx.disjoint_union(nx.complete_graph(4), nx.complete_graph(4))
    joined.remove_edges_from(((0, 1), (4, 5)))
    joined.add_edges_from(((0, 4), (1, 5)))
    records = []
    for graph, expected in ((nx.complete_graph(4), 6), (joined, 12), (nx.petersen_graph(), 0)):
        n, body, coords = coloring_program(graph)
        data = read_domains(ForkFormula(tuple(range(1, n+1)), tuple(body)))
        _, _, _, holes = data
        assert residual_rank(holes) == 0
        source = guarded_request_rings(n, body)
        counts = Counter(source.rows)
        recovered = read_domains(fork_formula(BinaryLowSource(counts)))
        assert residual_rank(recovered[3]) == 0
        edges = list(coords)
        cycles = kernel([(1 << i) | (1 << j) for i, j in edges])
        words = [combine(cycles, mask) for mask in range(1 << len(cycles))]
        good = 0
        for first, second in product(words, repeat=2):
            bits = {n: 0}
            for i, e in enumerate(edges):
                a, b, c = coords[e]
                bits[a], bits[b] = (first >> i) & 1, (second >> i) & 1
                bits[c] = bits[a] ^ bits[b]
            ok = all(any(bits[abs(v)] == (v > 0) for v in row) for row in body)
            assert ok == ((first | second) == (1 << len(edges))-1)
            if ok and not good:
                old = {**dict.fromkeys(range(1, n+1), 1), **{n+v: bit for v, bit in bits.items()}}
                word = source.extend(old)
                assert all(any(word[abs(v)] == (v > 0) for v in row) for row in source.rows)
            good += ok
        assert good == expected, (len(edges), good)
        if graph is joined:
            assert len({v for hole in holes for v in hole}) < 3*len(edges)
        records.append((len(edges), len(words)**2, good, len(counts)))
    return records


def logarithmic_fork_program():
    n, rows = tetra_records(3, side=4)
    source = BinaryLowSource(Counter(guarded_request_rings(n, rows).rows))
    _, _, _, holes = read_domains(fork_formula(source))
    axes = normal_dictionary(holes, 3)
    assert residual_rank(holes) == 0 and len(axes)-len(basis(axes)) == 3
    success = priced_fork_word(source.counts, 3, residual_limit=0)
    assert source.cost(success) == 0
    return len(source.counts), len(axes)


if __name__ == "__main__":
    print("Valid plane-cover dictionaries with invariant rank", dictionary_checks(), flush=True)
    print("Pinned tests against full projected images", pinned_controls(), flush=True)
    print("Cubic edges, affine words, nowhere-zero words, proper source clauses", graph_checks(), flush=True)
    print("Joined tetrahedra and torus, original clauses and measured coordinates",
          logarithmic_fork_program(), flush=True)
