"""Check actual clauses, feasible separator records, all small deletions and grouped orders."""

from collections import Counter
from itertools import combinations, product
from random import Random

import networkx as nx

from budgeted_cuts_on_euler_clause_orders import (
    boundary_record, certified_visits, grouped_cuts, minimum_word, order_marks, signed_types,
    triangle_law, windows_after_cuts,
)
from check_affine_xor_path_evidence import direct_loss
from counted_boundaries_on_a_private_clause_cycle import BITS
from joint_parity_messages_for_clause_windows import BlockWindowLaw


def spectral_and_cut_controls():
    rng = Random(2783)
    graphs = [nx.complete_multipartite_graph(2, 2, 2, 2), nx.complete_bipartite_graph(6, 6)]
    graphs.extend(nx.random_regular_graph(6, n, seed=n) for n in (18, 28, 44))
    comparisons = affordable = parallel = 0
    widths = []
    for graph in graphs:
        n = len(graph)
        visits = certified_visits(graph)
        size = len(visits)
        assert sorted(order_marks(visits)) == list(range(size))
        assert Counter(tuple(sorted((a, visits[(i+1) % size]))) for i, a in enumerate(visits)) == Counter(
            tuple(sorted(e)) for e in graph.edges())
        if n <= 12:
            shores = [set(s) for k in range((n+2)//3, 2*n//3+1) for s in combinations(range(n), k)]
        else:
            shores = [set(rng.sample(range(n), rng.randrange((n+2)//3, 2*n//3+1))) for _ in range(18)]
        edges = graph.edges()
        shore_data = [(s, sum((a in s) != (b in s) for a, b in edges)) for s in shores]
        assert all(3*cut >= n for _, cut in shore_data)
        limit = 135*n//832
        if limit <= 2:
            all_cuts = [s for k in range(limit+1) for s in combinations(range(size), k)]
        else:
            all_cuts = [tuple(rng.sample(range(size), rng.randrange(1, limit+1))) for _ in range(100)]
        all_cuts.append(grouped_cuts(n))
        smallest = size
        for removed in all_cuts:
            windows = windows_after_cuts(size, removed)
            if max(map(len, windows)) > 42:
                continue
            assert 128*13*len(removed) <= 6*45*n
            assert sum(map(len, windows)) == size-len(removed)
            affordable += 1
            parallel += any(len({visits[i] for i in sites}) < len(sites) for sites in windows)
            broken = set(removed) | {(i-1) % size for i in removed}
            for shore, cut in shore_data:
                surviving = cut-sum((visits[i] in shore) != (visits[(i+1) % size] in shore) for i in broken)
                live, rank = boundary_record(visits, windows, shore)
                assert surviving >= cut-2*len(removed) and 2*live >= surviving
                assert 2496*live >= 11*n and 3*rank >= 2*live
                smallest = min(smallest, live)
                comparisons += 1
        grouped = [v for v in range(n) for _ in range(3)]
        for sites in windows_after_cuts(size, grouped_cuts(n)):
            assert len(sites) <= 41
        owners = [set(grouped[i] for i in sites) for sites in windows_after_cuts(size, grouped_cuts(n))]
        assert sum(map(len, owners)) == n
        widths.append((n, limit, smallest))
    try:
        certified_visits(nx.circulant_graph(30, (1, 2, 3)))
    except ValueError as e:
        assert "spectral" in str(e)
    else:
        raise AssertionError("an unexpanded six-regular cycle passed the certificate")
    return comparisons, affordable, parallel, widths


def literal_controls():
    rows = draws = 0
    records = []
    graph = nx.complete_bipartite_graph(6, 6)
    for n, graph in ((12, graph), (28, nx.random_regular_graph(6, 28, seed=28))):
        tours = order_marks(certified_visits(graph))
        for negative in BITS:
            types = signed_types(tours, negative)
            ordered = triangle_law(tours, types)
            assert len(ordered.clauses) == 45*n and ordered.trace_witness is not None
            assert len({abs(v) for row in ordered.clauses for v in row}) == 11*n+1
            word, least = minimum_word(ordered, tours, types)
            assert direct_loss(ordered.clauses, word) == least == (3*n-2 if negative else 0)
            assert 16*least >= len(ordered.clauses) if negative else least == 0
            rows += len(ordered.clauses)
            for mark, f in zip(tours, ordered.transfers, strict=True):
                a, b = types[mark]
                for x, y, h, j, z in product(BITS, repeat=5):
                    assert f.costs[x, y, h, j][z] == (1+(x^y))*((h != a)+(j != b)) + (h == j == z == 0)
            grouped_order = tuple(range(3*n))
            grouped = triangle_law(grouped_order, types)
            assert grouped.core_rows == ordered.core_rows
            assert {f.packet.edge: f.matrices for f in grouped.transfers} == {
                f.packet.edge: f.matrices for f in ordered.transfers}
            model = BlockWindowLaw(grouped)
            assert model.state_boundary()[1] <= 3
            if n == 12:
                sample = model.draw(rng=Random(97+negative))
                assert len(sample) == 11*n+1 and direct_loss(grouped.clauses, sample) >= 0
                draws += 1
            records.append((n, negative, least, model.state_boundary()[1]))
    return rows, draws, records


if __name__ == "__main__":
    print("Balanced splits, affordable cuts, parallel-window examples and tested widths", spectral_and_cut_controls())
    print("Printed rows, complete grouped draws and native minima", literal_controls())
