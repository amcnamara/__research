"""Verify the finite maximum-matching certificate and the all-side weight construction."""

from collections import Counter, deque
from functools import lru_cache
from math import isqrt
from random import Random

from check_optimal_shared_inversions_for_matching_by_forest_parity import mask
from check_shared_negations_on_matching_products import pack
from forced_changes_of_named_bipartite_matching_witnesses import mask_of
from shared_inversions_for_maximum_cardinality_matching import (
    change_levels, maxima, partial_matchings, three_maximum, three_table, weight_maximum,
)
from total_matching_witness_from_positive_row_coverage import compile_total_matching


# A six-change rank assignment on all 512 masks would have to restrict to this list.
INCOMPATIBLE = (48,50,52,56,58,60,176,184,186,190,250,304,312,316,318,380,442,444,510,511)


def six_change_obstruction():
    """Exhaust all possible output/level choices on the twenty specified inputs."""
    words = partial_matchings(3)
    labels = []
    for g in INCOMPATIBLE:
        choices = maxima(g,words)
        low = g.bit_count()-choices[0].bit_count()
        # Rename the columns once so the full input chooses its diagonal.
        if g == 511:
            choices = [273]
        labels.append([(w,r) for w in choices for r in range(low,7)])
    links = [[] for _ in labels]
    compat = {}
    for i,g in enumerate(INCOMPATIBLE):
        for j,h in enumerate(INCOMPATIBLE):
            if i == j or g & ~h:
                continue
            links[i].append(j)
            links[j].append(i)
            compat[i,j] = [sum(1 << k for k,(b,s) in enumerate(labels[j]) if r < s or r == s and a & ~b == 0)
                           for a,r in labels[i]]
            compat[j,i] = [sum(1 << k for k,(a,r) in enumerate(labels[i]) if r < s or r == s and a & ~b == 0)
                           for b,s in labels[j]]
    nodes = 0

    def possible(sets):
        nonlocal nodes
        nodes += 1
        to_check = deque(compat)
        while to_check:
            i,j = to_check.popleft()
            old = sets[i]
            keep = old
            while old:
                bit = old & -old
                old -= bit
                if not (compat[i,j][bit.bit_length()-1] & sets[j]):
                    keep -= bit
            if not keep:
                return False
            if keep != sets[i]:
                sets[i] = keep
                to_check.extend((k,i) for k in links[i] if k != j)
        multiple = [i for i,s in enumerate(sets) if s.bit_count() > 1]
        if not multiple:
            return True
        i = min(multiple,key=lambda k:sets[k].bit_count())
        remaining = sets[i]
        while remaining:
            bit = remaining & -remaining
            remaining -= bit
            child = sets[:]
            child[i] = bit
            if possible(child):
                return True
        return False

    assert not possible([(1 << len(row))-1 for row in labels])
    return len(labels),sum(map(len,labels)),len(compat)//2,nodes


def check_words(program, n, graphs, options=None):
    c = program.circuit
    values = c.evaluate(pack(graphs,n*n),(1 << len(graphs))-1)
    outputs = []
    for k,g in enumerate(graphs):
        word = mask(values,program.incidence,1 << k)
        used = [divmod(e,n) for e in range(n*n) if word >> e & 1]
        assert not word & ~g
        assert len({i for i,_ in used}) == len(used) == len({j for _,j in used})
        size = options[g] if options is not None else maximum_size(n,g)
        assert word.bit_count() == size
        outputs.append(word)
    return outputs


def maximum_size(n,graph):
    """Independent row/available-column DP, including the option to expose the row."""
    @lru_cache(None)
    def remaining(i, cols):
        if i == n:
            return 0
        choices = (graph >> (i*n)) & cols
        best = remaining(i+1,cols)
        while choices:
            edge = choices & -choices
            choices -= edge
            best = max(best,1+remaining(i+1,cols^edge))
        return best
    return remaining(0,(1 << n)-1)


def actual_priors():
    n=3
    graphs = list(range(512))
    optimum = [maximum_size(n,g) for g in graphs]
    prior = compile_total_matching(n)
    values = prior.base.circuit.evaluate(pack(graphs,9),(1 << 512)-1)
    sizes = Counter((optimum[g],mask(values,prior.base.incidence,1 << g).bit_count(),
                      mask(values,prior.incidence,1 << g).bit_count()) for g in graphs)
    assert len([1 for g in graphs if optimum[g] > mask(values,prior.base.incidence,1 << g).bit_count()]) == 255
    p = three_maximum()
    words = check_words(p,n,graphs,optimum)
    assert words == three_table() and p.circuit.ops.count(2) == len(p.circuit.inversions) == 3
    rank = change_levels(words)
    assert rank[-1] == 7
    # Recover an actual, saturated chain and count genuine output decreases.
    g = 511
    chain = [g]
    while g:
        children = [g ^ (1 << e) for e in range(9) if g >> e & 1]
        g = next(h for h in children if rank[chain[-1]] == rank[h]+bool(words[h] & ~words[chain[-1]]))
        chain.append(g)
    assert sum(bool(words[h] & ~words[g]) for g,h in zip(chain,chain[1:])) == 7
    lex = [min(maxima(g,partial_matchings(3))) for g in graphs]
    assert change_levels(lex)[-1] == 8
    return dict(sizes),len(p.circuit.ops),len(p.circuit.inversions),chain


def exhaustive_weight():
    totals = []
    for n in (1,2,3,4):
        p = weight_maximum(n)
        assert len(p.circuit.inversions) == (n*n-1).bit_length()
        words = partial_matchings(n)
        # A subset-max transform independently counts each maximum cardinality once.
        sizes = [0]*(1 << (n*n))
        for w in words:
            sizes[w] = w.bit_count()
        for e in range(n*n):
            for g in range(1 << (n*n)):
                if g >> e & 1:
                    sizes[g] = max(sizes[g],sizes[g ^ (1 << e)])
        for first in range(0,len(sizes),512):
            check_words(p,n,list(range(first,min(len(sizes),first+512))),sizes)
        totals.append((n,len(p.circuit.ops),len(p.circuit.inversions),len(sizes)))
    return totals


def growing():
    rng = Random(307144)
    n=12
    p = weight_maximum(n)
    graphs = [0,(1<<(n*n))-1,1,3,1|(1<<n),mask_of(range(n))]
    for k in range(n+1):
        rows = rng.sample(range(n),k)
        cols = rng.sample(range(n),k)
        graphs.append(sum(1<<(n*i+j) for i in rows for j in cols))
        graphs.append(sum(1<<(n*i+j) for i,j in zip(rows,cols,strict=True)))
    check_words(p,n,graphs)
    # Grow a genuine deletion stream by reading the actual selected word each time.
    g = (1 << (n*n))-1
    last = None
    rises = drops = 0
    for m in range(n*n,-1,-1):
        v = p.circuit.evaluate([(g >> e)&1 for e in range(n*n)],1)
        w = mask(v,p.incidence,1)
        if last is not None:
            assert last.bit_count()-w.bit_count() in (0,1)
            drops += last.bit_count()-w.bit_count()
            rises += bool(w & ~last)
        if m:
            assert w
            g ^= w & -w
        last = w
    assert drops == n and rises >= n*n-n
    branches = Counter()
    for j in range(1,513):
        k = 1 << (2*j+1)
        a = isqrt(k)
        side = a+1
        old = ((side-1)**2).bit_length()
        low = (side*side-side).bit_length()
        high = (side*side-1).bit_length()
        zero_digit = 4*k < (2*a+1)**2
        assert old == 2*j+1 and high == old+1 and low == old+int(zero_digit)
        branches['zero' if zero_digit else 'one'] += 1
    return n,len(p.circuit.ops),len(p.circuit.inversions),len(graphs),drops,rises,dict(branches)


if __name__ == '__main__':
    print('prior/three-NOT outputs and actual chain',actual_priors(),flush=True)
    print('twenty-graph obstruction: sites, labels, inclusions, search nodes',six_change_obstruction(),flush=True)
    print('all nonempty-layer circuits',exhaustive_weight(),flush=True)
    print('side twelve and the growing side sequence',growing())
