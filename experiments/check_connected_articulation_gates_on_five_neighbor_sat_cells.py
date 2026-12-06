"""Test the physical gate table, growing Hall witnesses, actual debit and previous admissions."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from random import Random

import networkx as nx

from binary_low_services_on_numbered_sat import BinaryLowSource
from charged_quartet_cuts_on_expanding_sat_sources import majority_word
from clause_transversals_from_signed_horn_region_queries import NominationRegions
from connected_articulation_gates_on_five_neighbor_sat_cells import articulation_requests
from forcing_four_literal_clauses_on_five_neighbor_sat_cells import regularize_pair_requests
from ordinary_sat_from_five_neighbor_conflict_components import compile_conflict_components
from physical_words_from_logarithmic_sat_matching_deficiency import ConflictTreeSource
from positive_prices_at_six_use_sat_conflict_roots import price_chart, repair_old
from sat_words_by_maximum_matching_deficiency import matching_core, normalize, residual
from sat_words_from_articulation_prices_at_physical_conflict_roots import articulation_word


def gate_table():
    checked = 0
    for links, frustrated in ((1, False), (1, True), (2, False)):
        requests, gates = articulation_requests(links, 1, frustrated=frustrated)
        source = ConflictTreeSource(Counter(regularize_pair_requests(requests).rows))
        chart = price_chart(source)
        all_rows = chart.primary+chart.side
        names = {abs(lit) for row in all_rows for lit in row}
        gate_literals = [next(chart.labels[i][root] for i, row in chart.terms.items()
                              for root, term in row.items() if term == (v,)) for v in gates]
        costs = []
        for bits in product(range(2), repeat=len(gates)):
            rows = all_rows
            for lit, bit in zip(gate_literals, bits, strict=True):
                rows = tuple(row for _, row in residual(rows, lit if bit else -lit))
            partial, cost = articulation_word(rows, limit=12)
            word = {v: partial.get(v, 0) for v in names}
            word.update({abs(lit): bit^(lit < 0) for lit, bit in zip(gate_literals, bits, strict=True)})
            physical, actual = repair_old(source, chart, word)
            assert tuple(physical[v] for v in gates) == bits
            exact = 1-bits[0] + sum(a*(1-b) for a, b in zip(bits, bits[1:])) + frustrated*bits[-1]
            assert cost == actual == exact
            costs.append(cost)
            checked += 1
        print("implications, frustrated end and all pinned physical prices", links, frustrated, costs, flush=True)
    return checked


def compare_readers(old):
    counted = Counter(old)
    try:
        BinaryLowSource(counted)
    except ValueError as exc:
        assert "two-occurrence" in str(exc)
    else:
        raise AssertionError("the two-plus-three comparator accepted five separate scopes")
    tables = {}
    for row in old:
        row = sorted(row, key=abs)
        scope = tuple(map(abs, row))
        assert scope not in tables
        forbidden = sum(int(lit < 0) << i for i, lit in enumerate(row))
        tables[scope] = 255 ^ (1 << forbidden)
    try:
        NominationRegions(tables, rows=old)
    except ValueError as exc:
        assert "disjoint signed exact-one" in str(exc)
    else:
        raise AssertionError("the weighted Horn service accepted the five-scope incidence")


def inspect(tiles, *, frustrated=False, switch=False, torus=0, seed=25119):
    requests, _ = articulation_requests(1, tiles, frustrated=frustrated, torus_side=torus, torus_seed=seed)
    old = regularize_pair_requests(requests).rows
    if switch:
        rng = Random(25093)
        names = sorted({abs(lit) for row in old for lit in row})
        spelling = {v: name*rng.choice((-1, 1)) for v, name in zip(names, rng.sample(names, len(names)))}
        old = [tuple(spelling[abs(lit)]*(1 if lit > 0 else -1) for lit in row) for row in old]
    source = ConflictTreeSource(Counter(old))
    signs = Counter(lit for row in old for lit in row)
    assert all(signs[-lit] and signs[lit]+signs[-lit] == 5 for lit in signs)
    assert len({frozenset(map(abs, row)) for row in old}) == len(old)
    chart = price_chart(source)
    rows = chart.primary+chart.side
    primal = nx.Graph(edge for row in rows for edge in combinations(map(abs, row), 2))
    assert nx.is_connected(primal)
    prices = []
    model, price = articulation_word(rows, limit=(len(chart.primary)+1).bit_length()-1, prices=prices)
    _, actual = repair_old(source, chart, model)
    assert actual == price == int(frustrated)
    max_deficit = max(p.deficit for p in prices)
    global_deficit = matching_core(rows)[0]
    assert global_deficit >= tiles
    extra_rows = 10*torus**2+15 if torus else 0
    assert len(old) == 12245+55*tiles+int(frustrated)*3905+extra_rows
    majority = majority_word(old)
    failures = {i for i, row in enumerate(old) if not any(majority[abs(lit)]^(lit < 0) for lit in row)}
    end = len(requests)-(torus**2+1 if torus else 0)
    first = end-6*tiles
    guaranteed = {5*(first+6*j+i) for j in range(tiles) for i in (2, 4)}
    assert guaranteed <= failures
    if not switch:
        ranks = chart.local_cycle_ranks()
        spent = set()
        for i in range(first, end, 6):
            resources = {part for cell in range(i, i+5) for part in chart.scopes[cell]}
            assert len(resources) == 4 and not resources & spent
            assert all(ranks[part] == 0 for part in resources)
            spent.update(resources)
        if torus:
            cells = list(range(end, end+torus**2))
            grid = {part for cell in cells for part in chart.scopes[cell]}
            assert len(grid) == torus**2 and grid.isdisjoint(spent)
            assert all(not chart.components[part][2] for part in grid)
            axes = {abs(lit) for cell in cells for lit in chart.labels[cell].values()}
            assert len(axes) == torus**2 and nx.is_biconnected(primal.subgraph(axes))
            assert any(set(piece) == axes for piece in nx.biconnected_components(primal))
            for lane in range(4):
                selected = []
                for cell in cells:
                    site = abs(requests[cell][lane])
                    root = next(root for root, term in chart.terms[cell].items() if site in map(abs, term))
                    selected.append(abs(chart.labels[cell][root]))
                assert set(selected) == axes
        assert global_deficit == tiles+1+int(frustrated)
        assert max_deficit == 2+int(frustrated)
        assert sum(p.unary_copies for p in prices) == 22+10*int(frustrated)
    if tiles == 12 and not switch and not frustrated and not torus:
        prior = compile_conflict_components(source, allow_residual=True)
        assert matching_core(normalize(prior.primary+prior.side))[0] == 13
        assert source.cost(source.conflict_word(allow_residual=True)) == source.fit().loss == 2
        assert len(failures) == 684
        compare_readers(old)
    print("tiles, torus side, frustration, switch, old rows, global and maximum local deficit, unary debits, majority loss",
          tiles, torus, frustrated, switch, len(old), global_deficit, max_deficit,
          sum(p.unary_copies for p in prices), len(failures), flush=True)


if __name__ == "__main__":
    print("full pinned physical scores", gate_table(), flush=True)
    for n in (1, 2, 12, 36, 224):
        inspect(n)
    inspect(12, frustrated=True)
    inspect(12, switch=True)
    for side in (4, 7, 15, 16):
        inspect(side**2, torus=side, seed=25119+side)
    assert Fraction(2*223, 12245+55*223) >= Fraction(1, 55)
    assert Fraction(2*223, 12260+65*223) >= Fraction(1, 65)
    assert Fraction(2**42, 65) > 41917500000
