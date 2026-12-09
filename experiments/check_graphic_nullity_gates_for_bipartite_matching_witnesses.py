"""Evaluate the compiled gates on raw bits and check their entire named output."""

from collections import Counter
from itertools import permutations
from random import Random

from check_shared_negations_on_matching_products import pack
from forced_changes_of_named_bipartite_matching_witnesses import (
    mask_of, ordinary_selector, physical_port_words,
)
from graphic_nullity_gates_for_bipartite_matching_witnesses import compile_matching


def graph_invariants(n, graph):
    """Independent low-link DFS for connected components and the cyclic coordinates."""
    adj = [[] for _ in range(2*n)]
    for e in range(n*n):
        if graph & (1 << e):
            a, j = divmod(e, n)
            b = n+j
            adj[a].append((b, e))
            adj[b].append((a, e))
    entered = [-1]*(2*n)
    counter = 0
    bridges = 0

    def visit(v, parent_edge):
        nonlocal counter, bridges
        entered[v] = counter
        counter += 1
        earliest = entered[v]
        for w, e in adj[v]:
            if e == parent_edge:
                continue
            if entered[w] == -1:
                seen = visit(w, e)
                if seen > entered[v]:
                    bridges |= 1 << e
            else:
                seen = entered[w]
            earliest = min(earliest, seen)
        return earliest

    components = 0
    for v in range(2*n):
        if entered[v] == -1:
            components += 1
            visit(v, -1)
    return 2*n-components, graph ^ bridges


def actual_outputs(program, graphs):
    nbits = len(program.incidence)
    v = program.circuit.evaluate(pack(graphs, nbits), (1 << len(graphs))-1)
    wires = [*program.incidence, *program.reduced_positive, *program.reduced_negative]
    results = []
    for j in range(len(graphs)):
        bit = 1 << j
        masks = [sum(1 << k for k, wire in enumerate(wires[i:i+nbits]) if v[wire] & bit)
                 for i in range(0,len(wires),nbits)]
        rank, = [i for i, wire in enumerate(program.ranks) if v[wire] & bit]
        trace = ''.join('1' if v[wire] & bit else '0' for wire in program.circuit.inversions)
        results.append((*masks, rank, bool(v[program.dense] & bit), bool(v[program.sparse] & bit), trace))
    return results


def checked_cases(n, program, graphs, possible=None):
    count = Counter()
    outputs = {}
    b = n+program.bound-1
    all_edges = (1 << (n*n))-1
    for g, (word, yes, no, rank, dense, sparse, trace) in zip(graphs, actual_outputs(program, graphs), strict=True):
        forest_size, cyclic = graph_invariants(n, g)
        d = g.bit_count()-forest_size
        assert rank == max(d, g.bit_count()-b) and dense == (forest_size > b) and sparse != dense
        count['graphs'] += 1
        if possible is None:
            reference = ordinary_selector(n, g)
            if reference is None:
                continue
            chosen = mask_of(reference)
        else:
            matches = [p for p in possible if p & ~g == 0]
            if not matches:
                continue
            assert word in matches
            chosen = matches[0]
        count['feasible'] += 1
        count['dense' if dense else 'sparse'] += 1
        if d == g.bit_count()-b:
            count['tie'] += 1
        assert not word & ~g
        order = tuple(next(j for j in range(n) if word >> (i*n+j) & 1) for i in range(n))
        assert sorted(order) == list(range(n)) and mask_of(order) == word
        # All perfect matchings agree on the bridges, so one independent matching suffices.
        assert yes == (g if dense else cyclic | chosen) and yes ^ no == all_edges
        outputs[g] = (order, trace)
    return count, outputs


def exhaustive():
    totals = []
    for n, bound in ((1,1),(2,2),(3,1),(3,3),(4,2)):
        program = compile_matching(n, bound)
        assert len(program.circuit.inversions) == (n*n-n-bound+1).bit_length()
        possibilities = [mask_of(p) for p in permutations(range(n))]
        totals_for_side = Counter()
        for first in range(0,1 << (n*n),256):
            batch = list(range(first,min(first+256,1 << (n*n))))
            count, _ = checked_cases(n, program, batch, possibilities)
            totals_for_side.update(count)
        totals.append((n,bound,dict(totals_for_side)))
    return totals


def side_twelve():
    n = 12
    p = compile_matching(n)
    assert p.bound == 6 and len(p.incidence) == 144 and len(p.circuit.inversions) == 7
    assert p.circuit.ops.count(2) == 7 and set(p.circuit.ops) == {0,1,2,8,14}
    rng = Random(316912)
    perm = rng.sample(range(n),n)
    graph = mask_of(perm)
    fill = [e for e in range(n*n) if not graph & (1 << e)]
    rng.shuffle(fill)
    by_weight = [graph]
    for e in fill:
        graph |= 1 << e
        by_weight.append(graph)
    squares = [[i*n+j for i in pair for j in pair] for pair in ((0,1),(2,3))]
    twin = mask_of(range(n)) | sum(1 << e for row in squares for e in row)
    interventions = {twin}
    for x in squares[0]+squares[1]:
        interventions.add(twin ^ (1 << x))
    for a in squares[0]:
        for b in squares[1]:
            interventions.add(twin ^ (1 << a) ^ (1 << b))
    assert len(interventions) == 25
    # Six untouched singletons put the entire six-by-six component on the sparse tie.
    six = mask_of(range(n)) | sum(1 << (i*n+j) for i in range(6) for j in range(6))
    graphs = list(dict.fromkeys([*by_weight, *sorted(interventions), six, 0, (1 << n)-1]))
    count, out = checked_cases(n, p, graphs)
    assert set(g.bit_count() for g in by_weight) == set(range(12,145))
    assert [out[twin][1], out[twin^1][1], out[twin^1^(1 << 26)][1]] == ['1111101','1111110','1111111']
    for start, other in ((squares[0],squares[1]),(squares[1],squares[0])):
        for a in start:
            if mask_of(out[twin][0]) & (1 << a):
                middle = twin ^ (1 << a)
                for b in other:
                    if mask_of(out[middle][0]) & (1 << b):
                        last = middle ^ (1 << b)
                        assert out[twin][0] != out[middle][0] != out[last][0]
    port_cases = [(g,out[g][0]) for g in (by_weight[0], twin, six, by_weight[-1])]
    return len(p.circuit.ops), len(p.circuit.inversions), dict(count), physical_port_words(n, port_cases), len(port_cases)


if __name__ == '__main__':
    print('side, component bound, exhaustive raw graph and branch counts', exhaustive(), flush=True)
    print('side 12 gates including constants, NOTs, graph/branch counts, native clauses/sites, full words', side_twelve())
