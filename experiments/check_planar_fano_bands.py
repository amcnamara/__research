"""Compare the planar band decoder with exhaustive optima and literal packet words."""

from fractions import Fraction
from itertools import product
from random import Random

import networkx as nx

from four_class_fano_cells import crossing, solve as disk_solve
from high_load_fano_ports import available_packets
from joining_fano_diamonds_into_one_component import relayed_diamond_rows
from minimizing_planar_fano_bands import Factor, band_minimum, solve
from selecting_the_planar_fano_boundary_orders import parity_cycle, two_cells
from shared_fano_nae_exteriors import wire_packets


def exact_comparisons():
    rng = Random(78521)
    graphs = [g for g in nx.graph_atlas_g() if len(g) >= 2 and nx.is_connected(g)
              and nx.is_bipartite(g) and nx.check_planarity(g)[0]]
    graphs.extend(nx.grid_2d_graph(*shape) for shape in ((3, 4), (3, 6), (2, 11)))
    comparisons = words = 0
    for graph in graphs:
        colors = nx.bipartite.color(graph)
        for side in (0, 1):
            hubs = sorted(v for v in graph if colors[v] == side)
            sites = sorted(v for v in graph if colors[v] != side)
            index = {v: i+1 for i, v in enumerate(sites)}
            factors = {}
            for i, h in enumerate(hubs):
                scope = tuple(index[v] for v in graph[h])
                costs = {bits: rng.randrange(9) for bits in product(range(2), repeat=len(scope))}
                factors[-i-1] = Factor(scope, costs)
            optimum = min(sum(f.value(dict(zip(index.values(), bits))) for f in factors.values())
                          for bits in product(range(2), repeat=len(sites)))
            words += 2**len(sites)
            arity = max(len(f.sites) for f in factors.values())
            for period in (1, 2, 3, 5):
                word, result = band_minimum(factors, period)
                score = sum(f.value(word) for f in factors.values())
                assert result["retained_lower_bound"] <= optimum <= score
                assert score <= optimum+result["omitted_range"]
                assert result["peak_variables"] <= 3*(period+arity*(period-1))
                comparisons += 1
    return comparisons, words


def joined_order_cycles(modules, seed=None):
    """Every module is an odd order demand; binary equality tables join consecutive ones."""
    classes = 6*modules+modules-1
    banks = available_packets(classes)
    joins = []

    def rectangle(a, b, m, n):
        left = [banks[a].pop() for _ in range(m)]
        right = [banks[b].pop() for _ in range(n)]
        joins.extend((x, y, 1) for x, y in product(left, right))
        return left[0]

    for module in range(modules):
        base = 6*module
        for i in range(3):
            left = [base+2*((i-1) % 3)+j for j in range(2)]
            right = [base+2*i+j for j in range(2)]
            if i == 0:
                right.reverse()
            ends = [rectangle(a, b, 3, 3) for a, b in zip(left, right)]
            joins.append((*ends, 1))
        if module:
            relay = 6*modules+module-1
            rectangle(base-5, relay, 2, 3)
            rectangle(base, relay, 2, 3)
    return wire_packets(2*classes, joins, seed)


def crossed_rims(modules, seed=None, padding=0):
    banks = available_packets(5*modules)
    joins = []

    def rectangle(a, b, m, n, phase):
        left = [banks[a].pop() for _ in range(m)]
        right = [banks[b].pop() for _ in range(n)]
        joins.extend((x, y, phase) for x, y in product(left, right))
        return left

    for i in range(modules):
        a, b, c, d, z = range(5*i, 5*i+5)
        first = rectangle(a, c, 3, 3, 1)
        second = rectangle(b, d, 3, 3, 1)
        joins.append((first[0], second[0], 1))
        for x, y, phase in ((a, b, 1), (b, c, -1), (c, d, -1), (d, a, 1)):
            left = rectangle(x, y, 2, 3, phase)
            if x in (a, c):
                extra = banks[z].pop()
                joins.extend((p, extra, 1) for p in left)
        if i:
            rectangle(z-5, z, 2, 3, 1)
    return wire_packets(10*modules+padding, joins, seed)


def native_comparisons():
    decoded = old_controls = 0
    for rows, optimum in ((crossing(True, 5), 2), (two_cells(27), 0), (parity_cycle(3, 11), 0)):
        old = disk_solve(rows, paired_disks=True)
        assert old["native_loss"] == optimum
        band = solve(rows, 8)
        assert band["native_loss"] == optimum
        old_controls += 1
    for modules in (1, 2, 3, 5):
        for seed in (None, 37):
            rows = joined_order_cycles(modules, seed)
            disk = disk_solve(rows, paired_disks=True)
            assert disk["auxiliary_disks"] == 0
            assert Fraction(disk["paired_disk_error_bound"]) == Fraction(3*modules, 2)
            assert disk["native_loss"] == 0
            result = None
            for period in (1, 2, 3, 5, 8):
                result = solve(rows, period)
                assert result["retained_lower_bound"] == 0
                assert result["native_loss"] <= result["omitted_range"]
                assert result["large_component_budget"] == 0
                decoded += 1
            if seed is not None:
                print("Modules, paired-disk error and actual loss, period-eight omitted range and actual loss:",
                      modules, disk["paired_disk_error_bound"], disk["native_loss"],
                      result["omitted_range"], result["native_loss"])
    large = solve(relayed_diamond_rows(3, [(1, 2, 3), (-1, 2, 3)]), 7)
    assert large["large_component_budget"] == 10 and large["total_range"] == 0
    for modules in (1, 2, 5, 12):
        rows = crossed_rims(modules, 17)
        paired = disk_solve(rows, paired_disks=True)
        assert paired["auxiliary_disks"] == 0
        assert Fraction(paired["paired_disk_error_bound"]) == Fraction(3*modules, 2)
        assert Fraction(paired["planar_minimum"]) == Fraction(3*modules, 2)
        assert paired["native_loss"] == 3*modules
        band = solve(rows, 14)
        assert band["total_range"] == 14*modules-1
        assert 2*modules <= band["native_loss"] < 3*modules
        print("Crossed rims, paired-disk error and actual loss, band lower and actual loss:",
              modules, paired["paired_disk_error_bound"], paired["native_loss"],
              band["retained_lower_bound"], band["native_loss"])
    padded = crossed_rims(1, 37, padding=15)
    cutoff = Fraction(2*len(padded), 4560)
    assert solve(padded, 56)["native_loss"] == 2 < cutoff
    assert disk_solve(padded, paired_disks=True)["native_loss"] == 3 >= cutoff
    return decoded, old_controls


if __name__ == "__main__":
    comparisons, words = exact_comparisons()
    decoded, old = native_comparisons()
    print(f"{comparisons} band comparisons against {words} exhaustive words, "
          f"{decoded} decoded cycle chains, {old} previously solved native controls.")
