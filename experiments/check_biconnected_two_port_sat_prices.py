"""Certify the one-site obstruction, exact two-port message and the returned physical word."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product

import networkx as nx

from check_numbered_words_at_two_underpriced_sat_roots import expected_clauses
from forcing_four_literal_clauses_on_five_neighbor_sat_cells import regularize_pair_requests
from indexed_sat_prices_on_two_variable_separators import two_separator_old_word, two_separator_word
from maxsat_words_at_bounded_indexed_matching_deficiency import optimum_word
from physical_words_from_logarithmic_sat_matching_deficiency import ConflictTreeSource
from positive_prices_at_six_use_sat_conflict_roots import price_chart
from sat_words_by_maximum_matching_deficiency import matching_core, residual
from sat_words_from_articulation_prices_at_physical_conflict_roots import articulation_center, articulation_word
from signed_two_port_chains_of_five_neighbor_sat_cells import signed_chain, two_port_requests


def primal(chart):
    return nx.Graph(edge for row in chart.primary+chart.side for edge in combinations(map(abs, row), 2))


def joined_head(*, live_ports=False):
    n = 2
    requests = two_port_requests(n, terminal=(1, 3), join_leaves=True, live_ports=live_ports)
    source = ConflictTreeSource(Counter(regularize_pair_requests(requests).rows))
    chart = price_chart(source)
    first = 6*n-1 if live_ports else 7*n-2
    region = set(range(first, len(requests)))
    entry = tuple(next(chart.labels[first][r] for r, term in chart.terms[first].items() if term == (site,))
                  for site in (1, 3))
    local = tuple(chart.primary[i] for i in sorted(region)) + tuple(
        row for _, cells, side in chart.components if cells <= region for row in side)
    values = []
    for bits in product((0, 1), repeat=2):
        rows = local
        for lit, bit in zip(entry, bits):
            rows = tuple(row for _, row in residual(rows, lit if bit else -lit))
        _, cost = optimum_word(rows, limit=10)
        _, second = two_separator_word(rows, limit=10)
        assert cost == second == int(bits == (0, 0))
        values.append(cost)
    print("signed terminal labels, all four independent region prices", entry, values, flush=True)

    before = two_port_requests(n, terminal=(1, 3), live_ports=live_ports)
    s0 = ConflictTreeSource(Counter(regularize_pair_requests(before).rows))
    c0 = price_chart(s0)
    g0 = primal(c0)
    cut = set(nx.articulation_points(g0))
    leaves = [set(part)-cut for part in nx.biconnected_components(g0) if len(part & cut) == 1]
    assert len(cut) == 3 and len(leaves) == 2
    hit = set()
    for exposed in requests[-1][:2]:
        i, root = next((i, r) for i, row in c0.terms.items() for r, term in row.items() if exposed in term)
        axis = abs(c0.labels[i][root])
        _, cells, side = next(z for z in c0.components if z[0] == root and i in z[1])
        assert len(cells) == 2 and not side
        hit.update(k for k, leaf in enumerate(leaves) if axis in leaf)
    assert hit == {0, 1}
    g = primal(chart)
    # Check connectivity after deleting each name without the biconnected component routine.
    for deleted in g:
        start = next(v for v in g if v != deleted)
        seen = {deleted, start}
        stack = [start]
        while stack:
            for neighbor in g[stack.pop()]:
                if neighbor not in seen:
                    seen.add(neighbor)
                    stack.append(neighbor)
        assert len(seen) == len(g)
    print("old cut vertices, distinct leaf interiors and all single-site deletions", len(cut),
          sorted(map(len, leaves)), len(g), flush=True)


def pure_residual(rows):
    while True:
        signs = {lit for row in rows for lit in row}
        pure = {lit for lit in signs if -lit not in signs}
        if not pure:
            return rows
        rows = tuple(row for row in rows if pure.isdisjoint(row))


def chain_control(n, *, guarded, switched, live_ports=False):
    terminal = (1, 3) if guarded else None
    requests = two_port_requests(n, terminal=terminal, join_leaves=guarded, live_ports=live_ports)
    if switched:
        counts = expected_clauses(signed_chain(n, terminal=terminal, join_leaves=guarded, live_ports=live_ports))
    else:
        counts = Counter(regularize_pair_requests(requests).rows)
    source = ConflictTreeSource(counts)
    chart = price_chart(source)
    graph = primal(chart)
    assert nx.is_biconnected(graph)
    rows = chart.primary+chart.side
    global_deficit = matching_core(rows)[0]
    assert global_deficit >= n-1
    if not switched:
        witnesses = set()
        ranks = chart.local_cycle_ranks()
        for j in range(int(guarded), n):
            roots = {r for i in range(5*j, 5*j+5) for r in chart.scopes[i]}
            assert len(roots) == 4 and roots.isdisjoint(witnesses) and all(ranks[r] == 0 for r in roots)
            witnesses.update(roots)
    blank = 40*n if live_ports else 70*n-30
    assert len(source.rows) == blank + 3940*guarded
    assert len({frozenset(map(abs, row)) for row in source.rows}) == len(source.rows)
    votes = Counter(lit for row in source.rows for lit in row)
    assert all(votes[-lit] and votes[lit]+votes[-lit] == 5 for lit in votes)
    if live_ports and not switched:
        literal = regularize_pair_requests(requests).rows
        for tile in range(n):
            row = literal[5*(5*tile+2)]
            assert row[2] == -(8*tile+2) and all(votes[v] < votes[-v] for v in row)
    cap = (len(chart.primary)+1).bit_length()-1
    if n-2 > cap:
        try:
            articulation_word(rows, limit=cap)
        except ValueError as exc:
            assert "exceeds" in str(exc)
        else:
            raise AssertionError("the whole biconnected one-site service passed the small cap")
    prices = []
    physical = two_separator_old_word(counts, prices=prices)
    assert source.cost(physical) == 0
    one = source.cost(articulation_center(counts.elements()))
    if n-2 > cap:
        assert one >= (n if live_ports else 2*n)
    contrast = Counter(p.values[0]+p.values[3]-p.values[1]-p.values[2] for p in prices if len(p.values) == 4)
    copies = sum(p.copies for p in prices)
    assert copies == sum(p.received_rows for p in prices)
    largest = max(max(p.deficits) for p in prices)
    remaining = pure_residual(rows)
    if live_ports and not guarded:
        assert remaining == rows
    if switched and guarded and n == 16:
        if live_ports:
            assert (len(graph), len(prices), largest, copies, contrast, one) == (
                1560, 89, 3, 91, Counter({1:37, -1:30, 0:21}), 235)
            assert (len(rows), len(remaining), matching_core(remaining)[0]) == (1591, 1577, 32)
            try:
                articulation_word(remaining, limit=cap)
            except ValueError as exc:
                assert "exceeds" in str(exc)
            else:
                raise AssertionError("the one-site cap survived the fully shared rail")
        else:
            assert (len(graph), len(prices), largest, copies, contrast, one) == (
                1620, 96, 3, 92, Counter({1:50, 0:25, -1:20}), 250)
            assert (len(rows), len(remaining), matching_core(remaining)[0]) == (1606, 1502, 17)
            assert articulation_word(remaining, limit=cap)[1] == 0
        assert source.cost(source.conflict_word(allow_residual=True)) == 1
    print("tiles, guarded, switched, shared ports, old rows, axes, global and largest residual deficiency, "
          "copies, contrast, rows after pure elimination", n, guarded, switched, live_ports, len(counts),
          len(graph), global_deficit, largest, copies, dict(contrast), len(remaining), flush=True)


if __name__ == "__main__":
    joined_head()
    for size in (2, 12, 36, 80):
        chain_control(size, guarded=False, switched=False)
    for size in (2, 16, 40):
        chain_control(size, guarded=True, switched=False)
    chain_control(16, guarded=True, switched=True)
    joined_head(live_ports=True)
    for size in (2, 12, 36):
        chain_control(size, guarded=False, switched=False, live_ports=True)
    chain_control(16, guarded=True, switched=True, live_ports=True)
    chain_control(40, guarded=True, switched=False, live_ports=True)
    assert Fraction(2*128, 70*128+3910) >= Fraction(1, 51)
    assert Fraction(2**41, 51) > 41917500000
    assert Fraction(128, 40*128+3940) >= Fraction(1, 71)
    assert Fraction(2**42, 71) > 41917500000
