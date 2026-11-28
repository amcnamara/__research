"""Physical window comparisons on a chain of exact-active equality diamonds."""

from fractions import Fraction
from itertools import product
from math import isqrt
from random import Random

from diamond_separator_moments import EDGES
from interior_selector_marginal import A, W, bridge, mul, private, trace_chain
from physical_cycle_wall_locations import edge_slots
from sampler_local_views import mgg_edges


def graph(k):
    inside = [(4*j + u, 4*j + v) for j in range(k) for u, v in EDGES]
    return inside + [(4*j, 4*(j + 1)) for j in range(k - 1)]


def controls(spins, slots, sel, gates, rewards, selector_edges, edges):
    n = len(spins)
    pins = [int(s or not x) for s, x in zip(sel, spins)]
    packets = []
    for i, (u, v) in enumerate(edges):
        pair = edge_slots(spins[u], spins[v], slots[i],
                          sel[n + 2*i:n + 2*i + 2], gates[2*i:2*i + 2])
        packets.append(pair)
    clauses = pins + [value for pair in packets for value in pair]
    clauses.extend(int(s or not y) for s, y in zip(sel, rewards))
    for u, v in selector_edges:
        clauses.extend((int(not sel[u] or sel[v]), int(not sel[v] or sel[u])))
    return clauses, packets


def check_physical_transfers():
    k, spacers = 4, 2
    edges = graph(k)
    size = 4*k
    side = 1 + isqrt(size + 2*len(edges) - 1)
    selector_edges = mgg_edges(side)
    selected = set(range(4, 12))
    internal = [i for i, (u, v) in enumerate(edges) if u in selected and v in selected]
    boundary = [i for i, (u, v) in enumerate(edges) if (u in selected) != (v in selected)]
    assert len(internal) == 11 and len(boundary) == 2
    odds = Fraction(15*A + 3, 15*A + 5)
    rho = Fraction(W**spacers + 2, W**spacers - 1)
    minus, plus = odds / rho**2, odds * rho**2
    tables = [mul(private(i), bridge(spacers)) for i in range(2)]
    probes = [mul(private(i, probe=True), bridge(spacers, 1)) for i in range(2)]
    rng = Random(75281)
    for _ in range(24):
        zero = [rng.randrange(2) for _ in range(size)]
        zero[0], zero[12] = 0, 1
        for i in selected:
            zero[i] = 0
        one = [1 if i in selected else x for i, x in enumerate(zero)]
        slots = [rng.randrange(2) for _ in edges]
        exchanged = [s ^ (i in internal) for i, s in enumerate(slots)]
        sel = [rng.randrange(2) for _ in range(side**2)]
        gates = [rng.randrange(2) for _ in range(2*len(edges))]
        rewards = [rng.randrange(2) for _ in sel]
        old, old_packets = controls(zero, slots, sel, gates, rewards, selector_edges, edges)
        new, new_packets = controls(one, exchanged, sel, gates, rewards, selector_edges, edges)
        assert all(a == b for i, (a, b) in enumerate(zip(old_packets, new_packets)) if i not in boundary)
        inactive = sum(1 - sel[i] for i in selected)
        assert sum(old[:size]) - sum(new[:size]) == inactive
        assert sum(a != b for a, b in zip(old, new)) <= 20 + inactive
        order = list(range(len(old)))
        rng.shuffle(order)
        def weight(row):
            return trace_chain([tables[row[i]] for i in order] + [probes[sel[0]]])
        ratio = Fraction(weight(new), weight(old))
        assert minus**(20 + inactive) <= ratio <= minus**-20 * plus**inactive
    return 24


def relative_word(diamond):
    anchor = diamond & 1
    return (diamond >> 1) ^ (7 * anchor)


def internal_cost(diamond):
    return sum(((diamond >> u) ^ (diamond >> v)) & 1 for u, v in EDGES)


def check_window_fibers():
    words = 0
    for relatives in product(range(8), repeat=4):
        exterior = [2*r + anchor for r, anchor in zip(relatives, (0, 1, 0, 1))]
        fibers = [(exterior[0], 15*u, exterior[1], exterior[2], 15*v, exterior[3])
                  for u, v in product((0, 1), repeat=2)]
        keys = [(tuple(map(relative_word, row)),
                 sum((a ^ b) & 1 for a, b in zip(row, row[1:]))) for row in fibers]
        assert len(set(keys)) == 1
        totals = [sum(map(int.bit_count, row)) for row in fibers]
        assert [x - totals[0] for x in totals] == [0, 4, 4, 8]
        words += len(fibers)
    return words


def check_field_transfer():
    for t, field in ((Fraction(2, 5), Fraction(5, 6)), (Fraction(1, 8), Fraction(3, 4))):
        weights = [t**internal_cost(x) * field**x.bit_count() for x in range(16)]
        local = [sum(weights[anchor::2]) for anchor in (0, 1)]
        left = local
        for k in range(1, 4):
            by_last = [0, 0]
            for row in product(range(16), repeat=k):
                mass = 1
                for x in row:
                    mass *= weights[x]
                by_last[row[-1] & 1] += mass * t**sum((a ^ b) & 1 for a, b in zip(row, row[1:]))
            assert by_last == left
            left = [local[i] * (left[i] + t * left[1-i]) for i in (0, 1)]


if __name__ == "__main__":
    print(f"Checked {check_physical_transfers()} exact ternary transfer ratios with 64 selectors and shuffled wiring.")
    print(f"Checked {check_window_fibers():,} equal-statistic diamond words and their passive field ratios.")
    check_field_transfer()
    print("Checked the two-state source-field transfer on 8,736 complete words.")
