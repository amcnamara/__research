"""Cross-check all graph rails, the forest parity word, and the returned matching."""

from collections import Counter
from itertools import permutations
from random import Random

from check_graphic_nullity_gates_for_bipartite_matching_witnesses import graph_invariants
from check_shared_negations_on_matching_products import pack
from forced_changes_of_named_bipartite_matching_witnesses import (
    mask_of, matching_face, ordinary_selector, physical_port_words,
)
from graphic_nullity_gates_for_bipartite_matching_witnesses import GateList
from optimal_shared_inversions_for_matching_by_forest_parity import compile_optimal_matching


def tree_word(n, forest):
    """Subtree sizes determine the unique parity solution, when it exists."""
    near = [[] for _ in range(2*n)]
    for e in range(n*n):
        if forest >> e & 1:
            i,j = divmod(e,n)
            near[i].append((n+j,e))
            near[n+j].append((i,e))
    seen = set()
    word = 0

    def size(v, parent):
        nonlocal word
        assert v not in seen
        seen.add(v)
        total = 1
        for w,e in near[v]:
            if w != parent:
                child = size(w,v)
                if child % 2:
                    word |= 1 << e
                total += child
        return total

    even = True
    for v in range(2*n):
        if v not in seen and size(v,-1) % 2:
            even = False
    return word if even else None


def mask(values, wires, test):
    return sum(1 << e for e,w in enumerate(wires) if values[w] & test)


def permutation(n, word):
    order = tuple(next(j for j in range(n) if word >> (n*i+j) & 1) for i in range(n))
    assert sorted(order) == list(range(n)) and mask_of(order) == word
    return order


def check_batch(program, n, graphs, possible=None):
    v = program.circuit.evaluate(pack(graphs, n*n), (1 << len(graphs))-1)
    all_edges = (1 << (n*n))-1
    totals = Counter()
    answers = {}
    for index, graph in enumerate(graphs):
        test = 1 << index
        rank, cyclic = graph_invariants(n, graph)
        nullity = graph.bit_count()-rank
        assert [i for i,w in enumerate(program.levels) if v[w] & test] == [nullity]
        forest = mask(v, program.forest, test)
        assert not forest & ~graph and graph_invariants(n,forest) == (rank,0)
        assert mask(v, program.cyclic, test) == cyclic
        assert mask(v, program.noncyclic, test) == all_edges ^ cyclic
        totals['graphs'] += 1
        odd = tree_word(n, forest)
        if odd is not None:
            assert mask(v, program.odd_one, test) == odd
            assert mask(v, program.odd_zero, test) == all_edges ^ odd
            assert mask(v, program.positive, test) == cyclic | odd
            assert mask(v, program.negative, test) == all_edges ^ (cyclic | odd)
            totals['even_components'] += 1
            if odd.bit_count() > n:
                totals['odd_word_larger_than_matching'] += 1
        if possible is None:
            independent = ordinary_selector(n, graph)
            if independent is None:
                continue
            ref = mask_of(independent)
        else:
            matches = [p for p in possible if p & ~graph == 0]
            if not matches:
                continue
            ref = matches[0]
        assert odd is not None and (ref ^ odd) & ~cyclic == 0
        word = mask(v, program.incidence, test)
        assert not word & ~graph
        order = permutation(n, word)
        if possible is not None:
            assert word in matches and all(not ((m ^ odd) & ~cyclic) for m in matches)
        answers[graph] = order
        totals['feasible'] += 1
    return totals, answers


def all_small():
    large = GateList(1 << 40)
    output = large.either(0, (1 << 40)-1)
    assert large.right[output-large.inputs] == (1 << 40)-1
    cases = []
    for n in (1,2,3,4):
        p = compile_optimal_matching(n)
        assert len(p.circuit.inversions) == ((n-1)**2).bit_length() == p.circuit.ops.count(2)
        possible = [mask_of(order) for order in permutations(range(n))]
        totals = Counter()
        for k in range(0, 1 << (n*n), 512):
            counters, _ = check_batch(p, n, list(range(k, min(k+512, 1 << (n*n)))), possible)
            totals.update(counters)
        cases.append((n, len(p.circuit.ops), len(p.circuit.inversions), dict(totals)))
    return cases


def growing_cases(n):
    p = compile_optimal_matching(n)
    assert len(p.circuit.inversions) == ((n-1)**2).bit_length() == p.circuit.ops.count(2)
    assert set(p.circuit.ops) <= {0,1,2,8,14}
    rng = Random(82543+n)
    g = mask_of(rng.sample(range(n),n))
    by_weight = [g]
    missing = [e for e in range(n*n) if not g >> e & 1]
    rng.shuffle(missing)
    for e in missing:
        g |= 1 << e
        by_weight.append(g)
    assert len(by_weight) == n*n-n+1
    # Two opposite-imbalance bicliques have one compulsory bridge. An adjacent
    # balanced square contributes a second, unusable bridge on the same graph.
    def rectangle(rows, cols):
        return sum(1 << (n*i+j) for i in rows for j in cols)
    forced = n*2+2
    unused = 5
    special = (rectangle(range(3), range(2)) | rectangle(range(3,5), range(2,5)) |
               rectangle(range(5,7), range(5,7)) | (1 << forced) | (1 << unused) |
               sum(1 << ((n+1)*i) for i in range(7,n)))
    two = mask_of(range(n)) | rectangle(range(2), range(2)) | rectangle(range(2,4), range(2,4))
    graphs = list(dict.fromkeys([*by_weight, special, special ^ (1 << forced), special ^ (1 << unused),
                                 two, two^1, two^1^(1 << (2*n+2))]))
    totals, words = check_batch(p,n,graphs)
    assert mask_of(words[special]) & (1 << forced) and not mask_of(words[special]) & (1 << unused)
    assert (special ^ (1 << forced)) not in words
    ports = [(g,words[g]) for g in (special,two,by_weight[-1])]
    clauses, sites = physical_port_words(n,ports)
    return n, len(p.circuit.ops), len(p.circuit.inversions), dict(totals), (len(ports),clauses,sites)


def actual_facet_chain(n):
    p = compile_optimal_matching(n)
    graph = (1 << (n*n))-1
    signatures = []
    for d in range((n-1)**2,-1,-1):
        v = p.circuit.evaluate([graph >> e & 1 for e in range(n*n)],1)
        word = mask(v,p.incidence,1)
        assert not word & ~graph
        order = permutation(n,word)
        assert v[p.levels[d]] == 1
        signatures.append(tuple(v[w] for w in p.circuit.inversions))
        if d:
            for i,j in enumerate(order):
                child = graph ^ (1 << (n*i+j))
                if matching_face(n,child)[0] == d-1:
                    graph = child
                    break
            else:
                raise AssertionError('no facet deleting an actual output edge')
    assert all(a < b for a,b in zip(signatures,signatures[1:]))
    return n,len(signatures)-1,len(set(signatures)),graph.bit_count()


if __name__ == '__main__':
    print('side, gate entries, NOTs, exhaustive checks', all_small(), flush=True)
    print('growing raw graphs and original full words', [growing_cases(n) for n in (7,12)], flush=True)
    print('actual facet deletions, distinct NOT vectors, final raw edges', actual_facet_chain(12))
