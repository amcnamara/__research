"""Independent matching and gate checks for an initial sequence of weight-only inversions."""

from functools import cache
from itertools import permutations
from math import isqrt

from check_residue_and_shared_inverters_on_clique_permissions import layer_inverter, thresholds
from circuit_degrees_on_a_linear_sketch_syndrome import Circuit


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit
        mask -= bit


def incidence(order):
    return sum(1 << (len(order) * i + j) for i, j in enumerate(order))


def named_codes(order):
    width = max(1, (len(order) - 1).bit_length())
    inverse = tuple(order.index(j) for j in range(len(order)))
    return (incidence(order), sum(j << (width * i) for i, j in enumerate(order)),
            sum(i << (width * j) for j, i in enumerate(inverse)))


def rows_of(side, graph):
    return [(graph >> (side * i)) & ((1 << side) - 1) for i in range(side)]


def permitted(side, graph):
    rows = rows_of(side, graph)

    def visit(path, available):
        if len(path) == side:
            yield path
            return
        for bit in bits(rows[len(path)] & available):
            yield from visit(path + (bit.bit_length() - 1,), available ^ bit)

    return tuple(visit((), (1 << side) - 1))


def evaluate(circuit, inputs, universe):
    """Independent bit-parallel interpreter for the public AND/OR/NOT netlist."""
    values = list(inputs)
    inverted = []
    for table, parents in circuit.gates:
        if not parents:
            assert table in (0, 1)
            result = universe if table else 0
        elif len(parents) == 1:
            assert table == 1
            result = universe ^ values[parents[0]]
            inverted.append(result)
        else:
            assert len(parents) == 2 and table in (8, 14)
            a, b = (values[parent] for parent in parents)
            result = a & b if table == 8 else a | b
        values.append(result)
    return values, inverted


def two_squares():
    side = 12
    singles = sum(1 << (side * i + i) for i in range(4, side))
    square = [sum(1 << (side * i + j) for i in (b, b + 1) for j in (b, b + 1))
              for b in (0, 2)]
    full = singles | square[0] | square[1]
    options = cache(lambda graph: permitted(side, graph))
    layers = [set(), set(), set()]
    histories = 0
    for first in options(full):
        for a, b in ((0, 1), (1, 0)):
            for first_edge in bits(incidence(first) & square[a]):
                middle = full ^ first_edge
                assert len(options(middle)) == 2
                for second in options(middle):
                    for second_edge in bits(incidence(second) & square[b]):
                        last = middle ^ second_edge
                        terminal, = options(last)
                        for graph, order, layer, expected, eligible in zip(
                                (full, middle, last), (first, second, terminal),
                                layers, (16, 15, 14), (16, 14, 12)):
                            assert graph.bit_count() == expected
                            support = set().union(*(set(enumerate(p)) for p in options(graph)))
                            assert len(support) == eligible and set(enumerate(order)) <= support
                            layer.add(graph)
                        for small, large in ((terminal, second), (second, first)):
                            for x, y in zip(named_codes(small), named_codes(large)):
                                assert x & ~y and y & ~x and x.bit_count() == y.bit_count()
                        histories += 1
    assert histories == 64 and list(map(len, layers)) == [1, 8, 16]

    graphs = sorted(set.union(*layers))
    universe = (1 << len(graphs)) - 1
    cutoffs = range(5, 145, 4)
    flags = [sum((g.bit_count() >= k) << i for i, g in enumerate(graphs)) for k in cutoffs]
    assert flags == [universe] * 3 + [0] * 32
    net, negatives = layer_inverter(len(flags), list(range(len(flags) + 1)))
    values, inversions = evaluate(net, flags, universe)
    assert [values[i] for i in negatives] == [universe ^ f for f in flags]
    assert len(inversions) == 6 and all(v in (0, universe) for v in inversions)
    signature = ''.join(str(int(bool(v))) for v in inversions)

    # A different actual allocation on this host, including every feasible subgraph.
    # A missing singleton precludes a perfect matching, so all feasible inputs retain them.
    candidate = Circuit(144)
    outputs = [candidate.gate(0, ())] * 144
    for i in range(4, side):
        outputs[side * i + i] = side * i + i
    for b in (0, 2):
        diagonal = [side * i + i for i in (b, b + 1)]
        cross = [side * b + b + 1, side * (b + 1) + b]
        straight = candidate.gate(8, diagonal)
        swapped = candidate.gate(8, (candidate.gate(1, (straight,)), candidate.gate(8, cross)))
        for address in diagonal:
            outputs[address] = straight
        for address in cross:
            outputs[address] = swapped
    addresses = list(bits(square[0] | square[1]))
    tested = 0
    active = set()
    for pattern in range(1 << len(addresses)):
        g = singles | sum(edge for j, edge in enumerate(addresses) if pattern >> j & 1)
        matches = options(g)
        if matches:
            values, neg = evaluate(candidate, [(g >> i) & 1 for i in range(144)], 1)
            actual = sum(values[k] << i for i, k in enumerate(outputs))
            assert any(actual == incidence(m) for m in matches) and len(neg) == 2
            active.add(tuple(neg))
            tested += 1
    assert tested == 49 and len(active) == 4
    return histories, len(graphs), signature, tested


def profile_hosts(n):
    """Add one new diagonal vertex to the complete core with an opposite pair first."""
    graph = incidence(tuple(range(n)))
    yield graph
    for v in range(1, n):
        for u in range(v):
            for i, j in ((u, v), (v, u)):
                graph |= 1 << (n * i + j)
                yield graph


def direct_dimension(side, graph):
    """Prefix/suffix perfect-matching feasibility per edge, then ordinary component count."""
    rows = rows_of(side, graph)
    all_cols = (1 << side) - 1
    suffix = [set() for _ in range(side + 1)]
    suffix[side].add(0)
    for i in reversed(range(side)):
        suffix[i] = {used | e for used in suffix[i + 1] for e in bits(rows[i] & ~used)}
    if all_cols not in suffix[0]:
        return -1
    prefix = {0}
    adjacency = [set() for _ in range(2 * side)]
    for i, row in enumerate(rows):
        following = set()
        for used in prefix:
            for bit in bits(row & ~used):
                group = used | bit
                if (all_cols ^ group) in suffix[i + 1]:
                    following.add(group)
                    j = side + bit.bit_length() - 1
                    adjacency[i].add(j)
                    adjacency[j].add(i)
        prefix = following
    unseen = set(range(2 * side))
    components = 0
    while unseen:
        todo = [unseen.pop()]
        components += 1
        while todo:
            new = adjacency[todo.pop()] & unseen
            unseen -= new
            todo.extend(new)
    return sum(map(len, adjacency[:side])) - 2 * side + components


def ceiling_root(value):
    return 0 if value == 0 else isqrt(value - 1) + 1


def max_dimension(n, weight):
    """Largest face dimension attained at this exact feasible raw edge count."""
    low, high = 0, (n - 1) ** 2 + 1
    while high - low > 1:
        mid = (high + low) // 2
        if n + mid + ceiling_root(mid) <= weight:
            low = mid
        else:
            high = mid
    return low


def blocks(n, r):
    t = 1 << r
    low, high = n, n * n
    end = min(high, n + t + ceiling_root(t) - 1)
    result = [(low, end)]
    while end < high:
        low, end = end + 1, min(high, end + t)
        result.append((low, end))
    return result


def interval_checks(n):
    words = [incidence(p) for p in permutations(range(n))]
    feasible = {}
    by_weight = [[] for _ in range(n * n + 1)]
    game = {}
    for g in range(1 << (n * n)):
        available = [p for p in words if p & g == p]
        if available:
            feasible[g] = available[0]
            by_weight[g.bit_count()].append(g)
            game[g] = min(max((1 + game[g ^ e] for e in bits(p) if g ^ e in game),
                              default=0) for p in available)
    for w in range(n, n * n + 1):
        assert max(game[g] for g in by_weight[w]) == max_dimension(n, w)

    prices = {}
    for a in range(n, n * n + 1):
        drops = {}
        for b in range(a, n * n + 1):
            for g in by_weight[b]:
                drops[g] = max((drops[g ^ e] + (feasible[g ^ e] != feasible[g])
                                for e in bits(g) if g ^ e in drops), default=0)
            prices[a, b] = max(drops[g] for g in by_weight[b])
            assert prices[a, b] == min(b - a, max_dimension(n, b))
    for r in range(((n - 1) ** 2).bit_length() + 1):
        fewest = {n - 1: 0}
        for b in range(n, n * n + 1):
            fewest[b] = 1 + min(fewest[a - 1] for a in range(n, b + 1)
                                 if prices[a, b] < 1 << r)
        assert fewest[n * n] == len(blocks(n, r))
    return len(feasible), len(prices)


def rank_flags(circuit, events):
    """Use the registered shared inverter to produce positive exact-rank flags."""
    sub, outs = layer_inverter(len(events), list(range(len(events) + 1)))
    mapped = list(events)
    for table, parents in sub.gates:
        mapped.append(circuit.gate(table, tuple(mapped[i] for i in parents)))
    one = circuit.gate(1, ())
    return [circuit.gate(8, (events[i - 1] if i else one,
                             mapped[outs[i]] if i < len(events) else one))
            for i in range(len(events) + 1)]


def compile_small(n, r):
    source = Circuit(n * n)
    inputs = list(range(n * n))
    thresholds_raw = thresholds(source, inputs)
    chart = blocks(n, r)
    flags = rank_flags(source, [thresholds_raw[a] for a, _ in chart[1:]])
    prefix_cost = sum(table == 1 and len(parents) == 1 for table, parents in source.gates)
    order = [incidence(p) for p in permutations(range(n))]
    words = {g: next((p for p in order if p & g == p), 0) for g in range(1 << (n * n))}

    def positive(masks):
        return source.fold(14, (source.fold(8, (e.bit_length() - 1 for e in bits(g)), 1)
                                for g in masks), 0)

    ranks = []
    for low, high in chart:
        local = {}
        for g, w in words.items():
            if w and low <= g.bit_count() <= high:
                local[g] = max((local[g ^ e] + (words[g ^ e] != w)
                                for e in bits(g) if g ^ e in local), default=0)
        ranks.append(local)
    largest = max(max(group.values()) for group in ranks)
    shared_events = []
    for j in range(1, largest + 1):
        options = [source.gate(8, (f, positive(g for g, rank in group.items() if rank >= j)))
                   for f, group in zip(flags, ranks)]
        shared_events.append(source.fold(14, options, 0))
    labels = rank_flags(source, shared_events)
    outputs = []
    for bit in range(n * n):
        options = []
        for f, group in zip(flags, ranks):
            for j, label in enumerate(labels):
                accepting = (g for g, rank in group.items() if rank == j and words[g] >> bit & 1)
                options.append(source.fold(8, (f, label, positive(accepting)), 1))
        outputs.append(source.fold(14, options, 0))

    total_inputs = 1 << (n * n)
    universe = (1 << total_inputs) - 1
    columns = [sum(1 << g for g in words if g >> i & 1) for i in inputs]
    values, inverted = evaluate(source, columns, universe)
    assert prefix_cost == (len(chart) - 1).bit_length()
    assert len(inverted) <= prefix_cost + r
    seen = {}
    for g, word in words.items():
        if word:
            signature = tuple((v >> g) & 1 for v in inverted[:prefix_cost])
            assert signature == seen.setdefault(g.bit_count(), signature)
            assert sum(((values[o] >> g) & 1) << i for i, o in enumerate(outputs)) == word
    return sum(bool(w) for w in words.values()), len(source.gates), len(inverted)


def main():
    print("Two-square histories, distinct input graphs, six NOT outputs, feasible subhosts:",
          two_squares(), flush=True)
    profiles = 0
    for n in (1, 2, 3, 4, 5, 8, 12):
        for w, graph in enumerate(profile_hosts(n), n):
            assert graph.bit_count() == w
            assert direct_dimension(n, graph) == max_dimension(n, w)
            profiles += 1
    outcomes = [interval_checks(n) for n in (1, 2, 3, 4)]
    print("Explicit host dimensions, exhaustive feasible graphs/windows:", profiles, outcomes)
    circuits = [compile_small(n, r) for n in (2, 3)
                for r in range(((n - 1) ** 2).bit_length() + 1)]
    print("Compiled selectors (feasible inputs, gates, NOTs):", circuits)
    capacities = [len(blocks(12, r)) for r in range(8)]
    assert capacities == [132, 66, 33, 17, 9, 4, 2, 1]
    assert blocks(12, 5) == [(12, 49), (50, 81), (82, 113), (114, 144)]
    print("Side 12 required weight intervals at 0 through 7 downstream NOTs:", capacities)


if __name__ == "__main__":
    main()
