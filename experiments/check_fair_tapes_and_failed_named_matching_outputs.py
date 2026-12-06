"""Independent paid-wire and per-input error checks on literal matching incidences."""

from collections import Counter
from fractions import Fraction
from functools import reduce
from itertools import permutations, product
from operator import or_
from unittest.mock import patch

import fair_coin_circuits_for_named_matching_witnesses as owner
from oblivious_deletions_of_complete_bipartite_matching_inputs import all_row_streams


def named_words(side):
    return tuple(sum(1 << (side * i + j) for i, j in enumerate(cols))
                 for cols in permutations(range(side)))


def included(small, large):
    return small & large == small


def union(words):
    return reduce(or_, words, 0)


def increasing_tables(dim):
    tables = [0, 1]
    for bit in range(dim):
        tables = [low | (high << (1 << bit))
                  for low in tables for high in tables if included(low, high)]
    return tables


def literal_two(graph, words, activations):
    return union(m for m, on in zip(words, activations) if on and included(m, graph))


def two_events():
    words = named_words(2)
    assert words == (9, 6)
    feasible = [g for g in range(16) if any(included(m, g) for m in words)]
    assert len(feasible) == 7
    pairs = evaluations = 0
    for dim, count in enumerate((2, 3, 6, 20, 168)):
        tables = increasing_tables(dim)
        tapes = 1 << dim
        assert len(tables) == count
        for u, v in product(tables, repeat=2):
            a, b, both = u.bit_count(), v.bit_count(), (u & v).bit_count()
            assert both * tapes >= a * b
            least = min(a, b, a + b - 2 * both)
            assert 2 * least <= tapes and least ** 2 <= tapes * both
            # Every graph is one of four possible pairs of presence flags.
            for g in range(16):
                first, second = (included(m, g) for m in words)
                on_a, on_b = u if first else 0, v if second else 0
                by_edge = [on_a if (words[0] >> i) & 1 else on_b for i in range(4)]
                ok = 0
                for m in words:
                    if included(m, g):
                        rows = (1 << tapes) - 1
                        for i, bits in enumerate(by_edge):
                            rows &= bits if (m >> i) & 1 else ~bits
                        ok |= rows
                expected = (on_a ^ on_b).bit_count()
                assert ok.bit_count() == expected
                if g in feasible:
                    assert expected >= least
                evaluations += tapes
            pairs += 1
    score = {}
    for graph in (*words, 15):
        score[graph] = {s for s in range(4)
                        if literal_two(graph, words, (s & 1, s & 2)) in words}
    assert score == {9: {1, 3}, 6: {2, 3}, 15: {1, 2}}
    assert not set.intersection(*score.values())
    # Four positive wires, a disjoint two-bit AND for each matching.
    attempts = [(s & 3 == 3, s >> 2 == 3) for s in range(16)]
    for g in feasible:
        reports = [literal_two(g, words, flags) for flags in attempts]
        assert sum(r in words for r in reports) == (6 if g == 15 else 4)
        assert sum(bool(r) and r not in words for r in reports) == (g == 15)
    print("side two event pairs, graph/tape evaluations, success filters", pairs, evaluations, score)


def all_reports(tape_bits):
    """Enumerate every four-output monotone table on the two minima and their join."""
    words = named_words(2)
    keys = [g | (s << 4) for g in (*words, 15) for s in range(1 << tape_bits)]
    nkeys = len(keys)
    comparisons = [(i, j) for i, x in enumerate(keys) for j, y in enumerate(keys)
                   if x != y and included(x, y)]
    tables = [u for u in range(1 << nkeys)
              if all(not (u >> i & 1) or (u >> j & 1) for i, j in comparisons)]
    total = 0
    forbidden_full = 0
    for columns in product(tables, repeat=4):
        raw = [sum((c >> i & 1) << j for j, c in enumerate(columns)) for i in range(nkeys)]
        for j, key in enumerate(keys):
            g, s = key & 15, key >> 4
            maximal = raw[keys.index(15 | (s << 4))]
            clean = literal_two(g, words, [included(m, maximal) for m in words])
            if raw[j] in words and included(raw[j], g):
                assert clean in words
            if clean and clean not in words:
                assert g == 15 and raw[j] == 15
        if tape_bits == 0:
            correct = [r in words and included(r, g) for r, g in zip(raw, keys)]
            assert sum(correct) <= 2
            if correct[0] and correct[1]:
                assert raw[2] == 15
                forbidden_full += 1
        total += 1
    print("raw fair bits, scalar tables, all four-wire layouts, double unique success",
          tape_bits, len(tables), total, forbidden_full)


def affine_dimension(words):
    """Eliminate signed integer differences between incidence vectors over the rationals."""
    if not words:
        return -1
    rows = [[(g >> i & 1) - (words[0] >> i & 1) for i in range(9)] for g in words[1:]]
    rank = 0
    for i in range(9):
        pivot = next((j for j in range(rank, len(rows)) if rows[j][i]), None)
        if pivot is None:
            continue
        rows[rank], rows[pivot] = rows[pivot], rows[rank]
        for j in range(rank + 1, len(rows)):
            a, b = rows[rank][i], rows[j][i]
            rows[j] = [a * x - b * y for x, y in zip(rows[j], rows[rank])]
        rank += 1
    return rank


def read_gates(circuit, outputs, key):
    values = [(key >> i) & 1 for i in range(circuit.inputs)]
    paid = []
    for table, parents in circuit.gates:
        assert all(0 <= j < len(values) for j in parents)
        if not parents:
            assert table in (0, 1)
            value = table
        elif len(parents) == 1:
            assert table == 1
            value = 1 - values[parents[0]]
            paid.append(value)
        else:
            assert len(parents) == 2 and table in (8, 14)
            a, b = (values[j] for j in parents)
            value = a & b if table == 8 else a | b
        values.append(value)
    word = sum(values[w] << i for i, w in enumerate(outputs))
    return word, tuple(paid)


def parent_trace():
    compiled = []
    original = owner.compile_by_rank

    def capture(*args):
        result = original(*args)
        compiled.append(result)
        return result

    with patch.object(owner, "compile_by_rank", capture):
        assert owner.omit_one_face_rank() == (4, 11264, 758, Fraction(3, 4))
    (circuit, wires, _, _), = compiled
    words = named_words(3)
    paid = Counter()
    success = Counter()
    signatures = {}
    for g in range(512):
        live = [m for m in words if included(m, g)]
        dimension = max(0, affine_dimension(live))
        for tape in range(4):
            key = g | (tape << 9)
            out, sig = read_gates(circuit, wires, key)
            assert len(sig) == 2
            expected = live[0] if live and dimension != tape else 0
            assert out == expected
            signatures[key] = sig, out
            success[g] += bool(out)
            paid[sig] += 1
    for x, (sig, out) in signatures.items():
        for bit in range(11):
            if x >> bit & 1:
                previous, old_word = signatures[x ^ (1 << bit)]
                assert sig <= previous
                if sig == previous:
                    assert included(old_word, out)
    assert Counter(success.values()) == {0: 265, 3: 246, 4: 1}
    print("original scalar gate evaluations, named graph/tapes, signature counts, passing tapes",
          2048 * len(circuit.gates), len(signatures), sorted(paid.items()), sorted(Counter(success.values()).items()))


def hard_matrices(words):
    top = frozenset(words)
    facets = [frozenset(m for m in words if not m & (1 << j)) for j in range(3)]
    sets = {top}
    for facet in facets:
        ordered = sorted(facet)
        assert len(ordered) == 4
        for index in range(1, 16):
            sets.add(frozenset(w for j, w in enumerate(ordered) if index >> j & 1))
    by_graph = {union(s): s for s in sets}
    assert len(by_graph) == len(sets) == 37
    assert all(s == frozenset(m for m in words if included(m, g)) for g, s in by_graph.items())
    return by_graph, facets


def omit_graph(omitted, by_graph, facets, words):
    """Four monotone ranks on the other 36 matrices, extended to every nine-bit input."""
    y = by_graph[omitted]
    special = next((t for t in facets if y <= t), None)
    partial = {}
    for graph, live in by_graph.items():
        if graph == omitted:
            continue
        if special is not None and (len(live) == 6 or (len(live) == 4 and live != special)):
            rank, word = 3, min(set(words) - special)
        else:
            inside = special is not None and live <= special
            rank = len(live) - 1 - int(inside and y < live)
            word = min(live - y) if inside and live - y else min(live)
        assert 0 <= rank < 4 and word in live
        partial[graph] = rank, word
    ranks, outputs = [], []
    for graph in range(512):
        below = [(r, m) for g, (r, m) in partial.items() if included(g, graph)]
        rank = max((r for r, _ in below), default=0)
        out = union(m for r, m in below if r == rank)
        if graph in partial:
            assert (rank, out) == partial[graph]
        ranks.append(rank)
        outputs.append(out)
    circuit, wires, levels, _ = owner.compile_by_rank(9, 9, ranks, outputs)
    assert levels == 4
    return circuit, wires


def common_errors():
    words = named_words(3)
    by_graph, facets = hard_matrices(words)
    steps = Counter()
    comparisons = 0
    for omitted in by_graph:
        circuit, wires = omit_graph(omitted, by_graph, facets, words)
        trace = {g: read_gates(circuit, wires, g) for g in by_graph}
        assert all(len(sig) == 2 for _, sig in trace.values())
        assert {g for g, (out, _) in trace.items() if out not in by_graph[g]} == {omitted}
        # Always delete the currently named matching from the remaining candidates.
        graph, seen = 511, set()
        while trace[graph][0] in by_graph[graph]:
            out, sig = trace[graph]
            assert sig not in seen
            seen.add(sig)
            if graph == 511:
                next_set = next(t for t in facets if out not in t)
            else:
                next_set = by_graph[graph] - {out}
            assert next_set
            graph = union(next_set)
            assert graph in by_graph and not included(out, graph)
        assert graph == omitted
        steps[len(seen)] += 1
        comparisons += len(trace)
    print("hard nine-bit matrices, actual two-NOT circuit/matrix scores, failure depths",
          len(by_graph), comparisons, sorted(steps.items()))

    # A full four-hit challenge must choose a first facet excluding each possible report.
    all_facets = [frozenset(m for m in words if not m & (1 << j)) for j in range(9)]
    all_sets = [frozenset(m for i, m in enumerate(words) if bits >> i & 1)
                for bits in range(1, 64)]
    realized = {frozenset(m for m in words if included(m, g)) for g in range(512)}
    assert {s for s in realized if len(s) == 4} == set(all_facets)
    assert not any(len(s) == 5 for s in realized)
    assert all(not s or s == frozenset(words) or any(s <= f for f in all_facets)
               for s in realized)
    sizes = Counter()
    for mask in range(1, 512):
        chosen = [t for j, t in enumerate(all_facets) if mask >> j & 1]
        if not frozenset.intersection(*chosen):
            sizes[1 + sum(any(s <= t for t in chosen) for s in all_sets)] += 1
    assert min(sizes) == 37 and sizes[37] == 6
    print("first-facet covers, attaining three-facet choices", sum(sizes.values()), sizes[37])


def fresh_tape_check():
    words = named_words(3)
    tapes = list(range(64))
    paths = list(all_row_streams(3))
    common_hits = Counter()
    stage_success = Fraction()
    many_fresh = Fraction()
    for path in paths:
        per_step = [0] * len(path)
        for s in tapes:
            count = 0
            for j, (g, edge, k) in enumerate(path):
                out = union(m for i, m in enumerate(words) if s >> i & 1 and included(m, g))
                ok = out in words and included(out, g)
                stage_success += Fraction(int(ok), k)
                hit = int(ok and bool(out & edge))
                count += hit
                per_step[j] += hit
            common_hits[count] += 1
        fresh_law = [Fraction(1)]
        for eligible in per_step:
            p = Fraction(eligible, len(tapes))
            fresh_law = [a * (1 - p) + b * p
                         for a, b in zip(fresh_law + [0], [0] + fresh_law)]
        many_fresh += sum(fresh_law[2:])
    assert max(common_hits) == 1 and stage_success == common_hits[1]
    assert many_fresh > 0
    print("side-three common-tape paths, hits with shared tape, two or more with fresh tapes",
          len(paths) * len(tapes), sorted(common_hits.items()), many_fresh / len(paths))

    # A literal one-NOT two-choice selector on the original sixteen edge bits.
    first, second = (named_words(4)[i] for i in (0, 23))
    hit_counts = Counter()
    weighted_success = Fraction()
    for path in all_row_streams(4):
        for s in range(4):
            hits = 0
            for g, edge, k in path:
                a = bool(s & 1 and included(first, g))
                b = bool(s & 2 and included(second, g))
                out = (first if a else 0) | (second if (not a) and b else 0)
                ok = out in (first, second) and included(out, g)
                weighted_success += Fraction(int(ok), k)
                hits += int(ok and bool(out & edge))
            hit_counts[hits] += 1
    assert max(hit_counts) == 2
    assert weighted_success == sum(i * n for i, n in hit_counts.items())
    probability = weighted_success / (Fraction(29, 12) * sum(hit_counts.values()))
    assert probability <= Fraction(24, 29) < 1
    print("side-four one-NOT common-tape hit counts, single-matrix success, upper",
          sorted(hit_counts.items()), probability, Fraction(24, 29))


if __name__ == "__main__":
    all_reports(0)
    all_reports(1)
    two_events()
    parent_trace()
    common_errors()
    fresh_tape_check()
