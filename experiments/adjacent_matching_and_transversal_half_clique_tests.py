"""Perfect versus one-short tests, with a monotone half-clique reader for any supplied pairing."""

from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, permutations
from math import comb
from random import Random

from check_first_negation_on_total_bipartite_matching import rank_by_augmentation
from check_matching_duality_on_two_cliques_and_isolates import clique_projection, dual_of, materialize, maximum_clique
from check_shared_negations_on_matching_products import negations, pack
from circuit_degrees_on_a_linear_sketch_syndrome import Circuit
from cographic_local_normals import maximum_matching
from sampling_test_graphs_for_bounded_negation_matching_circuits import balanced_cover, draw_graph, extend, permutation_graph


def adjacent_base(side, rng):
    tag = rng.randrange(4)
    full = (1 << (side * side)) - 1
    if tag == 1:
        return full, True
    if tag == 3:
        h = (side + 1) // 2
        rows = rng.sample(range(side), h)
        cols = rng.sample(range(side), side + 1 - h)
        rectangle = sum(1 << (side * i + j) for i in rows for j in cols)
        return full ^ rectangle, False
    order = rng.sample(range(side), side)
    graph = permutation_graph(order)
    if tag == 2:
        return graph, True
    i = rng.randrange(side)
    return graph ^ (1 << (side * i + order[i])), False


def adjacent_draw(side, depth, rng):
    return draw_graph(side, depth, rng, base_draw=adjacent_base)


@lru_cache(maxsize=None)
def standard_pair_reader(w):
    """A zero-NOT circuit on positive ordinary edges in supplied pair order (unpaired vertex last)."""
    p = w // 2
    pairs = list(combinations(range(w), 2))
    indices = {edge: i for i, edge in enumerate(pairs)}
    circuit = Circuit(len(pairs))
    zero, one = circuit.gate(0, ()), circuit.gate(1, ())
    literals = range(2 * p)
    reach = [[one if a == b else zero for b in literals] for a in literals]
    for a, b in combinations(literals, 2):
        if a // 2 != b // 2:
            missing = indices[(a, b)]
            reach[a][b ^ 1] = missing
            reach[b][a ^ 1] = missing
    if w % 2:
        for a in literals:
            reach[a][a ^ 1] = indices[(a, w - 1)]
    for v in literals:
        reach = [[circuit.gate(14, (reach[i][j], circuit.gate(8, (reach[i][v], reach[v][j]))))
                  for j in literals] for i in literals]
    unsat = circuit.fold(14, (circuit.gate(8, (reach[a][a + 1], reach[a + 1][a]))
                              for a in range(0, 2 * p, 2)), 0)
    return dual_of((circuit, unsat))


def full_pairs(names):
    if not names:
        yield ()
        return
    a = names[0]
    for i in range(1, len(names)):
        for tail in full_pairs(names[1:i] + names[i + 1:]):
            yield (a, names[i], *tail)


def pair_orders(w):
    names = tuple(range(w))
    if w % 2 == 0:
        yield from full_pairs(names)
    else:
        for last in names:
            for paired in full_pairs(tuple(v for v in names if v != last)):
                yield (*paired, last)


def transversals(order):
    p = len(order) // 2
    sets = [1 << order[-1] if len(order) % 2 else 0]
    for j in range(p):
        a, b = order[2*j:2*j + 2]
        sets = [s | bit for s in sets for bit in (1 << a, 1 << b)]
    return sets


def supplied_pairing(graph):
    """Unrestricted public matching procurement on missing, unlooped graph edges."""
    w = len(graph)
    missing = [[j for j in range(w) if j != i and not (graph[i] >> j & 1)] for i in range(w)]
    mate = maximum_matching(missing)
    pairs = [(a, b) for a, b in enumerate(mate) if a < b]
    spare = [a for a, b in enumerate(mate) if b < 0]
    if len(spare) != w % 2:
        raise ValueError("the complement has no pairing covering all but the parity of its order")
    assert all(b in missing[a] for a, b in pairs)
    return tuple(v for pair in pairs for v in pair) + tuple(spare)


def reordered_edges(w, order):
    if sorted(order) != list(range(w)):
        raise ValueError("pair order must name all received vertices exactly once")
    return [tuple(sorted((order[i], order[j]))) for i, j in combinations(range(w), 2)]


def apply_pair_to_graph(graph, order):
    circuit, out = standard_pair_reader(len(graph))
    positive_inputs = [(graph[a] >> b) & 1 for a, b in reordered_edges(len(graph), order)]
    return bool(circuit.evaluate(positive_inputs, 1)[out])


def check_all_readers():
    total = good_on_invalid = valid_checks = gates = 0
    for w in (4, 5, 6):
        pairs = tuple(combinations(range(w), 2))
        index = {edge: i for i, edge in enumerate(pairs)}
        count = 1 << len(pairs)
        universe = (1 << count) - 1
        tables = pack(range(count), len(pairs))
        term = {}
        for group in combinations(range(w), (w + 1) // 2):
            mask = sum(1 << v for v in group)
            value = universe
            for edge in combinations(group, 2):
                value &= tables[index[edge]]
            term[mask] = value
        actual = 0
        for value in term.values():
            actual |= value
        circuit, out = standard_pair_reader(w)
        assert not negations(circuit)
        gates += len(circuit.gates)
        for order in pair_orders(w):
            oracle = 0
            for mask in transversals(order):
                oracle |= term[mask]
            positive_inputs = [tables[index[e]] for e in reordered_edges(w, order)]
            result = circuit.evaluate(positive_inputs, universe)[out]
            assert result == oracle and not (result & ~actual)
            valid = universe
            for i in range(0, w - 1, 2):
                edge = tuple(sorted(order[i:i + 2]))
                valid &= universe ^ tables[index[edge]]
            assert not ((result ^ actual) & valid)
            good_on_invalid += (result & ~valid).bit_count()
            valid_checks += valid.bit_count()
            total += count
    return total, valid_checks, good_on_invalid, gates


def check_capacity():
    summaries = []
    for n in range(2, 6):
        h = (n + 1) // 2
        left = (1 << n) - 1
        core = (1 << (2 * n)) - 1
        T = comb(n, h) * comb(n, n + 1 - h)
        for w in (2 * n + 1, 2 * n + 2):
            best = good = orders = 0
            for order in pair_orders(w):
                count = sum(not (s & ~core) and (s & left).bit_count() == h
                            for s in transversals(order))
                best = max(best, count)
                good += count
                orders += 1
            assert best == 1 << (n - 1)
            # Double count (uniform labelled shape, uniform pairing) incidences.
            assert good * comb(w, (w + 1) // 2) == orders * T * (1 << (w // 2))
            summaries.append((n, w, T, orders, best))
    return summaries


def check_actual_draws():
    rng = Random(477093)
    count = yes = native = 0
    for s, depth in ((3, 0), (5, 0), (9, 1), (10, 1), (24, 2), (57, 3)):
        for w in (2 * s + 1, 2 * s + 2):
            _, labels = clique_projection(w, (w + 1) // 2)
            for j in range(32):
                x, perfect = adjacent_draw(s, depth, rng)
                deficiency = s - rank_by_augmentation(s, x)
                assert deficiency == int(not perfect)
                y = ((1 << (s * s)) - 1) ^ x
                graph = materialize(w, labels, y)
                order = supplied_pairing(graph)
                if s <= 10 and j < 8:
                    clique = maximum_clique(graph)
                    assert clique.bit_count() == s + deficiency
                    assert apply_pair_to_graph(graph, order) == (not perfect)
                    native += 1
                count += 1
                yes += not perfect
    return count, yes, native


def exact_adjacent_conditioning():
    s, k = 3, 6
    child = Counter()
    child[((1 << 9) - 1, True)] = Fraction(1, 4)
    for p in permutations(range(s)):
        perm = permutation_graph(p)
        child[(perm, True)] += Fraction(1, 24)
        for i, j in enumerate(p):
            child[(perm ^ (1 << (s * i + j)), False)] += Fraction(1, 72)
    for i in range(s):
        for j in range(s):
            child[(balanced_cover(s, [i], [j])[0], False)] += Fraction(1, 36)
    assert len(child) == 34 and sum(child.values()) == 1
    anchors = [((permutation_graph(p), (), ()), True, Fraction(1, 1440)) for p in permutations(range(k))]
    anchors += [(balanced_cover(k, [i], [j]), False, Fraction(1, 72)) for i in range(k) for j in range(k)]
    good = Counter()
    cases = 0
    for anchor, positive, mass in anchors:
        selected = bool(anchor[0] & 1) != positive
        for item, probability in child.items():
            g, yes = item
            final = extend(s, k, anchor, positive, g)
            assert rank_by_augmentation(s + k, final) == s + k - int(not yes)
            if selected:
                good[item] += probability * mass
            cases += 1
    admitted = sum(good.values())
    assert admitted == Fraction(41, 72) and all(good[a] == admitted * p for a, p in child.items())
    return cases, len(child), admitted


def path_pair_switch():
    side, labels = clique_projection(8, 4)
    path = (0, 3, 1, 4, 2, 5)
    edges = [3 * min(a, b) + max(a, b) - 3 for a, b in zip(path, path[1:])]
    base = ((1 << (side * side)) - 1) ^ sum(1 << e for e in edges)
    initial = (0, 3, 1, 4, 2, 5, 6, 7)
    readings = []
    for edge in [None, *edges]:
        graph = materialize(8, labels, base if edge is None else base | (1 << edge))
        readings.append((apply_pair_to_graph(graph, initial),
                         apply_pair_to_graph(graph, supplied_pairing(graph))))
    assert readings == [(False, v) for v in (False, True, False, True, False, True)]
    return readings


if __name__ == "__main__":
    print("all (graph,pairing), valid pairs, sound YESs on invalid pairings, zero-NOT gates", check_all_readers())
    print("side, host, balanced cliques, pairings checked, sharp capacity", check_capacity())
    print("adjacent-rank graphs, positive clique labels, original clique and circuit checks", check_actual_draws())
    print("exact anchored full graphs, adjacent child atoms and retained mass", exact_adjacent_conditioning())
    print("original/reacquired pair on the six numbered path graphs", path_pair_switch())
