"""Literal controls for the cost of fixing a pivot before switching the summed loss."""

from collections import defaultdict
from itertools import product
from random import Random

from check_local_word_lists_at_balanced_pivots import forbidden_corner
from check_sat_loss_at_five_row_junctions import print_native
from check_switching_the_total_loss_of_pivot_tables import make_rows
from check_unconditioned_three_occurrence_native_sources import literal_score, transformed
from decoding_signed_nae_on_triangulated_surfaces import affine_solve
from minimizing_planar_fano_bands import Factor
from one_sided_pivot_costs import fix_pivots, pin_price, received_word
from recovering_signed_five_row_paths import recover_printed_junctions
from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word
from small_components_of_the_balanced_exterior import ExteriorComponents
from switching_the_total_loss_of_pivot_tables import expose_failed_rows, local_tables


def check_regret():
    rng = Random(1200)
    comparisons = 0
    for n in range(2, 8):
        pivots = set(range(n))
        for _ in range(12):
            tables = {}
            for j in range(n + 3):
                scope = tuple(sorted(rng.sample(range(n), rng.randint(1, min(n, 3)))))
                tables[j] = Factor(scope, {b: rng.randrange(4)
                                           for b in product((0, 1), repeat=len(scope))})
            full = [(dict(enumerate(b)), sum(f.value(dict(enumerate(b))) for f in tables.values()))
                    for b in product((0, 1), repeat=n)]
            optimum = min(v for _, v in full)
            for budget in (0, 1, 3, 10):
                pins, charge = fix_pivots(tables, pivots, n, budget)
                for word, old in full:
                    updated = word | pins
                    assert sum(f.value(updated) for f in tables.values()) <= old + charge
                    comparisons += 1
                assert min(v for w, v in full if pins.items() <= w.items()) <= optimum + charge
                assert charge <= budget
    return comparisons


def check_private_links():
    original, _ = forbidden_corner(3)
    rows, _, _, blocks = expose_failed_rows(original, 12, 1)
    model = ExteriorComponents(rows)
    marks = blocks[0]
    tables = local_tables(model, 20)
    for mark in marks:
        assert pin_price(tables, mark, {}, 12) == (1, 0)
    old_names = sorted(model.pivots - set(marks))
    tested = 0
    for old in product((0, 1), repeat=len(old_names)):
        boundary = dict(zip(old_names, old))
        for private in product((0, 1), repeat=len(marks)):
            pins = boundary | dict(zip(marks, private))
            observed = sum(f.value(pins) for f in tables.values())
            repaired = pins | {marks[0]: 1}
            after = sum(f.value(repaired) for f in tables.values())
            assert after == 0 and after <= observed
            tested += 1
    return rows, tested


def parity_packets(side):
    specs = []
    for i, j in product(range(side), repeat=2):
        scope = (1 + i*side+j, 1 + ((i+1) % side)*side+j, 1 + i*side+(j+1) % side)
        # A deterministic planted pattern with both values.
        rhs = sum(p % 3 == 0 for p in scope) % 2
        specs.extend((scope, b) for b in product((0, 1), repeat=3) if sum(b) % 2 != rhs)
    return make_rows(specs)


def check_parity():
    for side in (3, 5):
        rows, _ = transformed(parity_packets(side), Random(818 + side))
        model = ExteriorComponents(rows)
        tables = local_tables(model, 8)
        for p in model.pivots:
            assert pin_price(tables, p, {}, 8) == (3, 3)
        assert not fix_pivots(tables, model.pivots, 8, 0)[0]
        groups = defaultdict(list)
        for f in tables.values():
            groups[f.sites].append(f)
        equations = []
        for sites, factors in groups.items():
            costs = {b: sum(f.costs[b] for f in factors) for b in factors[0].costs}
            rhs = costs[(0, 0, 0)]
            assert all(v == (rhs ^ (sum(b) % 2)) for b, v in costs.items())
            equations.append((sum(1 << p for p in sites), rhs))
        solution, _ = affine_solve(equations)
        pins = {p: (solution >> p) & 1 for p in model.pivots}
        loss, word = model.complete_pivots(pins, 8)
        assert loss == literal_score(rows, word) == 0
    single = make_rows([((1, 2, 3), b) for b in product((0, 1), repeat=3) if sum(b) % 2])
    loss, word, bound, pins = received_word(single, 8, 8, 1)
    assert len(pins) == bound == 1 and loss == literal_score(single, word) == 0
    return single


def check_named(rows, budget):
    rng = Random(398)
    checked = 0
    for decorated in (False, True):
        printed = [r for packet in print_native(rows, decorated)[2] for r in packet]
        received, _ = transformed(printed, rng)
        source, flag, mapping = recover_printed_junctions(received)
        cost, word, bound, _ = received_word(source, 20, 12, budget)
        full = _physical_word(received, source, flag, mapping, word, cost)
        assert cost == literal_score(received, full) == 0 and bound <= budget
        checked += len(received)
    return checked


if __name__ == "__main__":
    rows, faces = check_private_links()
    single = check_parity()
    print("pointwise regret comparisons", check_regret())
    print("complete old/private boundaries", faces)
    print("scrambled microscopic clauses", check_named(rows, 0) + check_named(single, 1))
