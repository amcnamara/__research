"""Check completion soundness and every output bit on both matching promises."""

from collections import Counter
from itertools import permutations
from random import Random

from check_optimal_shared_inversions_for_matching_by_forest_parity import mask, permutation, tree_word
from check_shared_negations_on_matching_products import pack
from forced_changes_of_named_bipartite_matching_witnesses import mask_of, ordinary_selector, physical_port_words
from kleene_matching_on_partial_permissions import augmenting_matcher
from total_matching_witness_from_positive_row_coverage import compile_total_matching


def partial(n, word, graph):
    assert not word & ~graph
    occupied = [(e//n,e%n) for e in range(n*n) if word >> e & 1]
    return len({i for i,_ in occupied}) == len(occupied) == len({j for _,j in occupied})


def batch(program, ordinary, n, graphs, perms=None):
    source, named = ordinary
    p = program.base
    full = (1 << len(graphs))-1
    bits = pack(graphs, n*n)
    values = p.circuit.evaluate(bits, full)
    chosen_graphs = [values[w] for w in p.positive]
    completed = source.evaluate(chosen_graphs, full)
    for e in range(n*n):
        assert not chosen_graphs[e] & ~bits[e]
        assert not chosen_graphs[e] & values[p.negative[e]]
        assert not values[p.odd_one[e]] & values[p.odd_zero[e]]
        assert not values[p.incidence[e]] & ~completed[named[e]]
    totals = Counter()
    results = {}
    for k,graph in enumerate(graphs):
        t = 1 << k
        pword = mask(values,p.incidence,t)
        word = mask(values,program.incidence,t)
        pos = mask(values,p.positive,t)
        ref = mask(completed,named,t)
        forest = mask(values,p.forest,t)
        odd_components = tree_word(n, forest) is None
        if n == 3 and graph == 27:
            # One square and two isolates leave the cyclic inputs true even
            # after all locally admissible parity values have disappeared.
            assert pos == 27 and mask(values,p.negative,t) == 0
            assert mask(values,p.odd_one,t) == mask(values,p.odd_zero,t) == 0
        feasible = (ordinary_selector(n,graph) is not None if perms is None else
                    any(m & ~graph == 0 for m in perms))
        assert partial(n,ref,pos) and partial(n,pword,graph)
        assert bool(values[program.accepted] & t) == feasible
        if feasible:
            assert word == pword
            permutation(n,word)
        else:
            assert word == 0
            totals['NO_odd_component' if odd_components else 'NO_even_components'] += 1
            if pword:
                totals['nonempty_prior_on_NO'] += 1
            domains = mask(values,p.odd_one,t) | mask(values,p.odd_zero,t)
            if odd_components:
                assert domains != (1 << (n*n))-1
            else:
                assert domains == (1 << (n*n))-1
        totals['YES' if feasible else 'NO'] += 1
        results[graph]=(word,pword)
    return totals,results


def exhaustive():
    tables = []
    for n in (1,2,3,4):
        p = compile_total_matching(n)
        source = augmenting_matcher(n,return_witness=True)
        perms = [mask_of(q) for q in permutations(range(n))]
        assert p.base.circuit.ops.count(2) == ((n-1)**2).bit_length()
        totals = Counter()
        for first in range(0,1 << (n*n),512):
            graphs = list(range(first,min(1 << (n*n),first+512)))
            counts,out = batch(p,source,n,graphs,perms)
            totals.update(counts)
            if n == 3 and 79 in out:
                assert out[79] == (0,10) and out[1] == (0,0)
        tables.append((n,len(p.base.circuit.ops),dict(totals)))
    return tables


def large():
    n = 12
    p = compile_total_matching(n)
    assert len(p.base.circuit.inversions) == 7
    ordinary = augmenting_matcher(n,return_witness=True)
    rng = Random(937128)
    def rectangle(rows, cols):
        return sum(1 << (n*i+j) for i in rows for j in cols)
    graphs = []
    repairs = []
    odd = []
    for t in range(2,n-1):
        for _ in range(3):
            a,b = rng.sample(range(n),n),rng.sample(range(n),n)
            # Opposite imbalances give two odd components even when both are cyclic.
            g = rectangle(a[:t],b[:t-1]) | rectangle(a[t:],b[t-1:])
            fixed = g | (1 << (n*a[0]+b[-1]))
            graphs.extend((g,fixed));repairs.append(fixed);odd.append(g)
    # A connected balanced tree with no PM and a nontrivial returned partial matching.
    fork = rectangle((0,), (0,1,2)) | rectangle((1,2),(0,))
    fork |= sum(1 << ((n+1)*i) for i in range(3,n))
    graphs.extend((fork,0,mask_of(range(n)),(1 << (n*n))-1))
    counts,out = batch(p,ordinary,n,graphs)
    assert all(out[g][0] == 0 for g in odd) and all(out[g][0] for g in repairs)
    assert out[fork][0] == 0 and out[fork][1].bit_count() == n-1
    ports = [(g,permutation(n,out[g][0])) for g in (repairs[0],repairs[-1])]
    return len(p.base.circuit.ops),len(p.base.circuit.inversions),dict(counts),out[fork][1].bit_count(),physical_port_words(n,ports)


if __name__ == '__main__':
    print('total circuit entries and all raw promise comparisons',exhaustive(),flush=True)
    print('side-twelve signs, counts, pre-filter partial size and two clause/port replays',large())
