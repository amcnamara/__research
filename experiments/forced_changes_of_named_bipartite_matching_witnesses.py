"""Shared-inversion cost of choosing a named perfect matching on every feasible graph."""

from itertools import permutations
from random import Random

from check_residue_and_shared_inverters_on_clique_permissions import layer_inverter
from check_shared_negations_on_matching_products import dual_rails, negations, pack
from cographic_local_normals import maximum_matching
from kleene_matching_on_partial_permissions import augmenting_matcher
from random_scores_on_paired_permanent_prints import doubled_host, matrix_target, paired_panel_layout


def mask_of(order):
    n = len(order)
    return sum(1 << (n * i + j) for i, j in enumerate(order))


def ordinary_selector(n, allowed):
    adjacency = [[] for _ in range(2 * n)]
    for i in range(n):
        for j in range(n):
            if allowed >> (n*i+j) & 1:
                adjacency[i].append(n + j)
                adjacency[n + j].append(i)
    mates = maximum_matching(adjacency)
    if any(j < 0 for j in mates):
        return None
    return tuple(v - n for v in mates[:n])


def matching_face(n, allowed):
    """Return dimension and all allowed coordinates that occur in some perfect matching."""
    order = ordinary_selector(n, allowed)
    if order is None:
        return -1, 0
    arcs = [sum(1 << j for j in range(n) if allowed >> (n*i+order[j]) & 1) for i in range(n)]
    reach = arcs[:]
    for v in range(n):
        for i in range(n):
            if reach[i] >> v & 1:
                reach[i] |= reach[v]
    components = {sum(1 << j for j in range(n) if reach[i] >> j & reach[j] >> i & 1)
                  for i in range(n)}
    support = 0
    for part in components:
        for i in range(n):
            if part >> i & 1:
                for j in range(n):
                    if part & arcs[i] & (1 << j):
                        support |= 1 << (n*i+order[j])
    return support.bit_count() - 2*n + len(components), support


def facet_chain(n, selector, start=None):
    """Delete one coordinate asked for by the actual selector at each facet."""
    graph = (1 << (n*n)) - 1 if start is None else start
    dimension, _ = matching_face(n, graph)
    if dimension < 0:
        raise ValueError("no perfect matching at the start of the chain")
    chain = []
    while True:
        order = tuple(selector(n, graph))
        if sorted(order) != list(range(n)) or mask_of(order) & ~graph:
            raise ValueError("the supplied circuit failed to select a legal perfect matching")
        chain.append((graph, order))
        if dimension == 0:
            return chain
        for i, j in enumerate(order):
            after = graph ^ (1 << (n*i+j))
            if matching_face(n, after)[0] == dimension - 1:
                graph = after
                dimension -= 1
                break
        else:
            raise AssertionError("no coordinate facet excluding the selected permutation")


def code(order, inverse=False):
    n = len(order)
    width = max(1, (n-1).bit_length())
    if inverse:
        out = [0] * n
        for i, j in enumerate(order):
            out[j] = i
        order = out
    return sum(j << (width * i) for i, j in enumerate(order))


def compiled_selector(n):
    N = n*n
    target, negative = layer_inverter(N, list(range(n, N+1)))
    source, match = augmenting_matcher(n, return_witness=True)
    rails = dual_rails(target, source, list(range(N)), negative)
    incidence = [rails[i][0] for i in match]
    width = max(1, (n-1).bit_length())
    row_codes = [target.fold(14, (incidence[n*i+j] for j in range(n) if j >> b & 1), 0)
                 for i in range(n) for b in range(width)]
    col_codes = [target.fold(14, (incidence[n*i+j] for i in range(n) if i >> b & 1), 0)
                 for j in range(n) for b in range(width)]
    return target, incidence, row_codes, col_codes


def small_domination_game(n):
    """Minimize over every selectable permutation, maximize over its deletable edges."""
    words = [mask_of(p) for p in permutations(range(n))]
    depth = {}
    count = steps = 0
    for graph in range(1 << (n*n)):
        visible = [p for p in words if not (p & ~graph)]
        if not visible:
            continue
        children = []
        for p in visible:
            following = [depth[graph ^ (1 << e)] for e in range(n*n)
                         if p >> e & 1 and (graph ^ (1 << e)) in depth]
            children.append(1 + max(following) if following else 0)
            steps += len(following)
        depth[graph] = min(children)
        actual_dimension, support = matching_face(n, graph)
        all_used = 0
        for p in visible:
            all_used |= p
        assert support == all_used and actual_dimension == depth[graph]
        count += 1
    return count, steps, depth[(1 << (n*n)) - 1]


def all_three_row_priorities():
    words = [mask_of(p) for p in permutations(range(3))]
    options = {g: [p for p in words if p & g == p] for g in range(512)}
    graphs = [g for g in options if options[g]]
    parents = {g: [g ^ (1 << e) for e in range(9) if g >> e & 1 and options[g ^ (1 << e)]]
               for g in graphs}
    dimensions = {g: matching_face(3, g)[0] for g in graphs}
    for priority in permutations(words):
        selected = {g: next(p for p in priority if p in options[g]) for g in graphs}
        decreases = {}
        for g in graphs:
            decreases[g] = max((decreases[h] + (selected[g] != selected[h]) for h in parents[g]),
                               default=0)
        assert decreases == dimensions
    return len(graphs) * 720


def changes_on_actual_chains():
    counts = []
    rng = Random(63107)
    for n in (2, 3, 4, 5, 8, 12, 20):
        rows = rng.sample(range(n), n)
        cols = rng.sample(range(n), n)

        def renamed(size, graph):
            permuted = sum(1 << (size * i + j) for i in range(size) for j in range(size)
                           if graph >> (size * rows[i] + cols[j]) & 1)
            result = ordinary_selector(size, permuted)
            old = [0] * size
            for t, v in enumerate(result):
                old[rows[t]] = cols[v]
            return old

        for chooser in (ordinary_selector, renamed):
            trace = facet_chain(n, chooser)
            assert len(trace) - 1 == (n-1)**2
            terminal = trace[-1][0]
            assert terminal.bit_count() == 2*n-1
            reached = {0}
            for _ in range(2*n-1):
                for i in range(n):
                    for j in range(n):
                        if terminal >> (n*i+j) & 1 and (i in reached or n+j in reached):
                            reached.update((i, n+j))
            assert len(reached) == 2*n
            for (upper, p), (lower, r) in zip(trace, trace[1:]):
                gone = upper ^ lower
                assert gone.bit_count() == 1 and gone & mask_of(p) and not (gone & lower)
                for old, new in ((mask_of(r), mask_of(p)), (code(r), code(p)),
                                 (code(r, inverse=True), code(p, inverse=True))):
                    assert old & ~new and new & ~old and old.bit_count() == new.bit_count()
            counts.append((n, len(trace) - 1))
    return counts


def check_compiled():
    counts = []
    rng = Random(815)
    for n in (1, 2, 3, 4, 5):
        N = n*n
        circuit, incidence, rows, columns = compiled_selector(n)
        budget = len(negations(circuit))
        assert budget == (N-n).bit_length()
        graphs = list(range(1 << N)) if n <= 4 else [rng.getrandbits(N) for _ in range(320)]
        selected = {}
        verified = 0
        for start in range(0, len(graphs), 512):
            data = graphs[start:start + 512]
            table = circuit.evaluate(pack(data, N), (1 << len(data)) - 1)
            for i, g in enumerate(data):
                if ordinary_selector(n, g) is None:
                    continue
                m = sum(((table[w] >> i) & 1) << j for j, w in enumerate(incidence))
                assert not (m & ~g) and m.bit_count() == n
                chosen = tuple(((m >> (n*r)) & ((1 << n)-1)).bit_length()-1 for r in range(n))
                assert tuple(sorted(chosen)) == tuple(range(n)) and m == mask_of(chosen)
                if n <= 4:
                    selected[g] = chosen
                for group, expected in ((rows, code(chosen)), (columns, code(chosen, inverse=True))):
                    assert sum(((table[w] >> i) & 1) << j for j, w in enumerate(group)) == expected
                verified += 1
        changes = None
        if selected:
            increasing = facet_chain(n, lambda _, graph: selected[graph])[::-1]
            values = circuit.evaluate(pack([g for g, _ in increasing], N), (1 << len(increasing)) - 1)
            signatures = [tuple((values[w] >> i) & 1 for w in negations(circuit))
                          for i in range(len(increasing))]
            assert all(a > b for a, b in zip(signatures, signatures[1:]))
            for outputs in (incidence, rows, columns):
                for i in range(len(increasing)-1):
                    assert any((values[w] >> i) & 3 == 1 for w in outputs)
            changes = len(increasing)-1
            assert changes == (n-1)**2
        counts.append((n, len(circuit.gates), budget, verified, changes))
    for n in range(1, 4097):
        lower = ((n-1)**2).bit_length()
        upper = (n*n-n).bit_length()
        assert lower <= upper <= lower + 1
    return counts


def four_weight_block_obstruction():
    """Force two matching changes while the side-12 eligibility thresholds stay fixed."""
    side = 12
    graph = mask_of(tuple(range(side)))
    for i, j in ((0, 1), (2, 3)):
        graph |= (1 << (side * i + j)) | (1 << (side * j + i))

    fixed_columns = tuple(range(4, side))
    orders = [order + fixed_columns for order in permutations(range(4))]

    def permitted_orders(edges):
        return [order for order in orders if mask_of(order) & ~edges == 0]

    cutoffs = range(5, side * side + 1, 4)
    weights = (16, 15, 14)
    flags = [sum(1 << i for i, cutoff in enumerate(cutoffs) if weight >= cutoff)
             for weight in weights]
    assert len(set(flags)) == 1
    inverter, _ = layer_inverter(len(cutoffs), list(range(len(cutoffs) + 1)))
    inverted_wires = negations(inverter)
    assert len(inverted_wires) == 6
    values = inverter.evaluate(pack(flags, len(cutoffs)), 0b111)
    assert all(values[wire] in (0, 0b111) for wire in inverted_wires)

    starts = permitted_orders(graph)
    assert len(starts) == 4
    traces = 0
    for first in starts:
        after_first = graph & ~(1 << first[0])
        middle = permitted_orders(after_first)
        assert len(middle) == 2 and first not in middle
        for second in middle:
            after_second = after_first & ~(1 << (2 * side + second[2]))
            last = permitted_orders(after_second)
            assert len(last) == 1 and second not in last
            assert (graph.bit_count(), after_first.bit_count(), after_second.bit_count()) == weights
            traces += 1
    return traces


def physical_port_words(n, cases):
    """Complete the supplied named matching, preserving its original port permissions."""
    vertices, edges, base_edges = doubled_host(n)
    clauses, fields, representatives = paired_panel_layout(vertices, edges)
    ports = (representatives[:n*n], representatives[base_edges:base_edges+n*n],
             representatives[2*base_edges:])
    for graph, order in cases:
        adjacency = [[] for _ in range(vertices)]
        for e, (a, b) in enumerate(edges):
            block, k = divmod(e, base_edges)
            if block >= 2:
                continue
            i, j = divmod(k, n)
            if k < n*n and j != (order[i] if block == 0 else i):
                continue
            adjacency[a].append(b)
            adjacency[b].append(a)
        match = maximum_matching(adjacency)
        assert min(match) >= 0
        selected = [int(match[a] == b) for a, b in edges]
        word = [0] + [0 if e is None else selected[e] for e in fields]
        assert all(any(word[abs(v)] == (v > 0) for v in row) for row in clauses)
        permissions = [[(graph >> (n*i+j)) & 1 for j in range(n)] for i in range(n)]
        target = matrix_target(permissions, len(fields), ports)
        assert all(allowed[value] for allowed, value in zip(target, word[1:], strict=True))
        assert sum(word[p] << e for e, p in enumerate(ports[0])) == mask_of(order)
    return len(clauses), len(fields)


def original_physical_words():
    controls = []
    for n in (2, 3, 4):
        chain = facet_chain(n, ordinary_selector)
        clauses, sites = physical_port_words(n, chain)
        controls.append((n, len(chain), clauses, sites))
    return controls


if __name__ == "__main__":
    print("feasible graphs, selectable feasible deletions, game value", [small_domination_game(n) for n in (2,3,4)])
    print("fixed-priority/graph exact maximum-change prices", all_three_row_priorities())
    print("adaptive facet flags with three verified output encodings", changes_on_actual_chains())
    print("side, gates, inversions, verified complete witnesses, strict signature decreases", check_compiled())
    print("side-12 matching traces with two changes in one four-weight block", four_weight_block_obstruction())
    print("side, complete matching words, original clauses and physical sites", original_physical_words())
