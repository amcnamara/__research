"""Price actual physical gates, incidence matchings before/after duplication and short MaxSAT multisets."""

from collections import Counter
from itertools import product
from random import Random

from forcing_four_literal_clauses_on_five_neighbor_sat_cells import regularize_pair_requests
from maxsat_words_at_bounded_indexed_matching_deficiency import optimum_word
from ordinary_sat_from_five_neighbor_conflict_components import compile_conflict_components
from physical_words_from_logarithmic_sat_matching_deficiency import ConflictTreeSource
from positive_prices_at_six_use_sat_conflict_roots import price_chart, repair_old
from punctured_sat_gates_at_two_underpriced_conflict_roots import gated_roots, lost_matching_ports
from sat_words_by_maximum_matching_deficiency import matching_core


def price(rows, bits):
    return sum(not any(bits[abs(lit)-1] ^ (lit < 0) for lit in row) for row in rows)


def ordinary_controls():
    rng = Random(16879)
    stats = Counter()
    for i in range(8000):
        n = rng.randrange(1, 8)
        family = [tuple(v if rng.randrange(2) else -v
                        for v in rng.sample(range(1, n+1), rng.randrange(1, min(n, 4)+1)))
                  for _ in range(rng.randrange(1, 2*n+5))]
        rows = [rng.choice(family) for _ in range(rng.randrange(2, 4*n+2))]
        if i%4 == 0:
            rows.extend(((), (1, -1), (1, 1)))
        expected = min(price(rows, bits) for bits in product((0, 1), repeat=n))
        word, score = optimum_word(rows, counts=stats)
        assert expected == score == price(rows, [word.get(v, 0) for v in range(1, n+1)])
    assert stats["rare_terminal"] and stats["branches"] and stats["tight_sat"]
    print("exhaustive ordinary multiset optima and reductions:", i+1, dict(stats), flush=True)


def lost_ports():
    for n in (1, 2, 5, 17, 64):
        old = regularize_pair_requests(lost_matching_ports(n)).rows
        source = ConflictTreeSource(Counter(old))
        unit = price_chart(source, doubled=False)
        chart = price_chart(source)
        assert unit.deficits() == (0, 0) and chart.deficits() == (n, n)
        assert chart.local_cycle_ranks().count(1) == n
        try:
            optimum_word(chart.primary+chart.side, limit=n-1)
        except ValueError:
            pass
        else:
            raise AssertionError("the indexed limit ignored a duplicate side clause")
    print("growing indexed deficits before/after charging identical binary rows:", 0, n, flush=True)


def gate_comparison():
    requests, gates = gated_roots()
    old = regularize_pair_requests(requests).rows
    source = ConflictTreeSource(Counter(old))
    assert len(source.active) == 5256 and len(old) == 51110
    degrees = Counter(abs(lit) for row in requests for lit in row)
    assert max(degrees.values()) == 4
    _, equations = source.aligned_system()
    assert max(Counter(abs(lit) for row in equations.values() for lit in row).values()) == 6
    for prior, required in ((True, (2, 4, (0, 0, 0))), (False, (3, 3, (1, 1, 1)))):
        chart = compile_conflict_components(source, allow_residual=True) if prior else price_chart(source)
        rows = chart.primary+chart.side
        delta = 8 if prior else 10
        assert chart.deficits() == (delta, delta) and matching_core(rows)[0] == delta
        model, ordinary = optimum_word(rows, limit=12)
        word, physical = repair_old(source, chart, model)
        chosen = tuple(word[v] for v in gates)
        assert (ordinary, physical, chosen) == required and source.cost(word) == physical
        assert len({abs(lit) for row in old for lit in row}) == len(word)
        print("prior, indexed deficit, ordinary price, physical price and gates:",
              prior, delta, ordinary, physical, chosen, flush=True)
        port_labels = []
        for root, cells, _ in chart.components:
            for i in cells:
                term = chart.terms[i][root]
                if len(term) == 1 and abs(term[0]) in gates:
                    port_labels.append((term[0], chart.labels[i][root]))
        assert len(port_labels) == 11
        prices = []
        for setting in product(range(2), repeat=3):
            old_bits = dict(zip(gates, setting, strict=True))
            fixed = {}
            for site, label in port_labels:
                value = old_bits[abs(site)] ^ (site < 0) ^ (label < 0)
                assert fixed.setdefault(abs(label), value) == value
            reduced = [tuple(lit for lit in row if abs(lit) not in fixed) for row in rows
                       if not any(fixed[abs(lit)] ^ (lit < 0) for lit in row if abs(lit) in fixed)]
            _, conditional = optimum_word(reduced, limit=18)
            i, j, t = setting
            expected = (1 if prior else 2)*(2-i-j)+i+j+(i+j)*(1-t)+t
            assert conditional == expected
            prices.append(conditional)
        print("prior and all eight pinned optimum values:", prior, tuple(prices), flush=True)


if __name__ == "__main__":
    ordinary_controls()
    lost_ports()
    gate_comparison()
