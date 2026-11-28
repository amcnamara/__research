"""Compare the cold triangle update maps with exact native sums and full completions."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
from random import Random

import networkx as nx

from budgeted_cuts_on_euler_clause_orders import certified_visits, order_marks, signed_types, triangle_law
from check_affine_xor_path_evidence import direct_loss
from check_short_trace_contexts import literal_packet
from counted_boundaries_on_a_private_clause_cycle import BITS, CountedClauseCycle
from finite_windows_for_cold_clauses import COLD, native_tables, window_mass
from thermal_triangle_states_on_euler_orders import TriangleStateLaw


def mixed(law):
    packets = [f.packet for f in law.transfers]
    for i in range(0, len(packets), 2):
        p = packets[i]
        packets[i] = literal_packet(p.left, p.right, p.helpers[0], "AB"[i//2 % 2], p.edge)
    return CountedClauseCycle(law.core_rows, packets)


def literal_one():
    comparisons = states = 0
    for types in (((0, 1), (1, 0), (0, 1)), ((0, 0), (0, 1), (1, 1))):
        full = triangle_law((0, 1, 2), types)
        for law in (full, mixed(full)):
            for removed in ((), (0,)):
                model = TriangleStateLaw(law, removed=removed)
                rows = law.core_rows + tuple(row for i, f in enumerate(law.transfers) if i not in removed
                                              for row in f.packet.rows)
                by_state = defaultdict(Counter)
                sites = sorted({abs(v) for row in law.clauses for v in row})
                for values in product(BITS, repeat=len(sites)):
                    word = dict(zip(sites, values))
                    h = tuple(word[f.packet.left] for f in law.transfers)
                    by_state[h][direct_loss(rows, word)] += 1
                    comparisons += 1
                actual = {h: sum(c*COLD**d for d, c in counts.items()) for h, counts in by_state.items()}
                assert all(model.state_mass(h) == value for h, value in actual.items())
                states += len(actual)
                z0 = model.base_mass()
                assert z0 <= sum(actual.values()) <= z0*(1+3*COLD)
    return comparisons, states


def random_map_controls():
    rng = Random(2803)
    compared = remote = conditioned = 0
    order = (0, 3, 1, 4, 2, 5)
    for signs in BITS:
        full = triangle_law(order, signed_types(order, signs))
        for law in (full, mixed(full)):
            for removed in ((), (0, 2)):
                model = TriangleStateLaw(law, removed=removed)
                actual = {h: model.state_mass(h) for h in product(BITS, repeat=model.size)}
                assert model.base_mass() <= sum(actual.values()) <= model.base_mass()*(1+3*COLD)**2
                for i, intervals in enumerate(model.intervals):
                    assert sum(b-a for a, b, _ in intervals) == 1
                    assert sum((b-a)*len(s) for a, b, s in intervals) < F(3, 4)
                    for h in actual:
                        if h[i]:
                            continue
                        values = dict(enumerate(h))
                        one = h[:i]+(1,)+h[i+1:]
                        p = F(actual[one], actual[h]+actual[one])
                        assert p == model.conditional(i, values)
                        total = F(0)
                        for interval in intervals:
                            a, b, parents = interval
                            chance = model.update_probability(i, interval, {j: values[j] for j in parents})
                            assert chance == max(F(0), min(F(1), (p-a)/(b-a)))
                            remote += len(parents) > 2 and 0 < chance < 1
                            total += (b-a)*chance
                        assert total == p
                        compared += 1
                for pin in BITS:
                    word = model.draw(rng, pins={1: pin})
                    assert word[law.transfers[1].packet.left] == pin and len(word) == 23
                    conditioned += 1
    return compared, remote, conditioned


def bare_core_moment(n):
    order = tuple(3*j+role for role in range(3) for j in range(n))
    law = triangle_law(order, signed_types(order))
    tables = native_tables(law)
    patterns = ((0, 0, 0), (0, 1, 1), (1, 0, 1), (1, 1, 0))
    target, base = {}, {}
    for record in product(range(4), repeat=n):
        bits = [patterns[record[m//3]][m%3] for m in order]
        base[record] = COLD**sum(bool(s) for s in record)
        target[record] = base[record]*window_mass(tables, range(len(order)), bits, closed=True)
    z, qz = sum(target.values()), sum(base.values())
    moment = sum(p*p/base[r] for r, p in target.items())*qz/(z*z)
    delta = (1-COLD)*COLD**4/(4+COLD**4)
    q = 3*COLD/(1+3*COLD)
    upper = 3*COLD*(1-delta)/(1+3*COLD*(1-delta))
    assert moment >= 1 + 2*n*(q-upper)**2 > 1
    for i in range(n):
        for exterior in product(range(4), repeat=n-1):
            weights = [target[exterior[:i]+(s,)+exterior[i:]] for s in range(4)]
            assert sum(weights[1:])/sum(weights) <= upper < q
    return len(target)


def growing_controls():
    rng = Random(2903)
    results = []
    for n in (12, 28, 44):
        graph = nx.complete_bipartite_graph(6, 6) if n == 12 else nx.random_regular_graph(6, n, seed=n)
        order = order_marks(certified_visits(graph))
        for negative in BITS:
            law = triangle_law(order, signed_types(order, negative))
            model = TriangleStateLaw(law)
            widths = [len(s) for s in model.neighbors]
            loads = [sum((b-a)*len(s) for a, b, s in intervals) for intervals in model.intervals]
            assert max(widths) <= 10 and max(loads) < F(3, 4)
            word = model.draw(rng)
            loss = direct_loss(law.clauses, word)
            assert len(word) == 11*n+1 and loss >= (3*n-2 if negative else 0)
            h = {i: word[f.packet.left] for i, f in enumerate(law.transfers)}
            for i in (0, n-1):
                pair = [model.state_mass(h | {i: bit}) for bit in BITS]
                assert model.conditional(i, h) == pair[1]/sum(pair)
            results.append((n, negative, max(widths), loss, max(loads) < F(2, 3)))
    return results


if __name__ == "__main__":
    print("Complete literal words and integrated state masses", literal_one())
    print("Exact update mixtures, interior remote thresholds and pinned native draws", random_map_controls())
    print("Core records with strictly excessive bare-core moment", [bare_core_moment(n) for n in (2, 4)])
    print("Triangles, NO switch, external sites, native sampled loss and load below 2/3", growing_controls())
