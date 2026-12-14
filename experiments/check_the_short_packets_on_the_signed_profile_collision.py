"""Actual plane elimination, homogeneous packet census and an untyped restriction."""
import sys
from collections import Counter
from itertools import combinations,product
from random import Random

import networkx as nx

from check_both_charges_after_every_conflict_pair_is_erased import restricted
from check_common_zeros_against_four_numbered_demand_rows import group_law
from dense_checks_on_numbered_demand_intervals import Dense, checks, columns
from exact_normalized_diagonals_by_three_block_marginals import marginals
from recovering_short_packets_from_ternary_and_quinary_planes import at_both
from shared_demand_sites_in_two_cubic_charge_graphs import Demands


def plane():
    rows = [tuple((-1 if a>>i&1 else 1)*(10+i) for i in range(3)) for a in range(1,8)]
    rows += [(j,j+1,j+2) for j in (1,4,7)]
    rows += [(-x,-y,10) for j in (1,4,7) for x,y in combinations(range(j,j+3),2)]
    rows += [(-a-1,-b-4,-c-7) for a,b,c in product(range(3),repeat=3) if (a+b+c)%3]
    forms = marginals(rows)
    h = Counter(forms)
    points = {x for x,n in h.items() if x>=2 and n==12 and not h[x^1]}
    tags = {x for x,n in h.items() if x>=2 and n==5 and h[x^1]==1}
    assert len(forms)==283 and len(tags)==len(points)==9
    graph = nx.Graph()
    for x in tags:
        [triple] = [s for s in combinations(points,3) if s[0]^s[1]^s[2]==x]
        graph.add_edges_from((x,v) for v in triple)
    assert nx.is_connected(graph) and set(dict(graph.degree).values())=={3}
    print("exact plane",len(forms),len(h),len(tags),len(points),len(graph.edges))


def residual(c):
    p = Demands(0,spread=c-2,segments=0)
    g = nx.Graph(p.edges)
    g.remove_edges_from(p.source.values())
    return sorted(g.subgraph(nodes).number_of_edges() +
                  sum(v in nodes for e in p.source.values() for v in e)
                  for nodes in nx.connected_components(g))


def census():
    for q in (3,5):
        for c in sorted({40+2*q,40+q}|set(range(q+5,41+q,5))):
            parts = residual(c)
            print("residual",q,c,parts)
            assert sum(parts)==300+c
            for k in range(1,len(parts)+1):
                for values in combinations(parts,k):
                    for losses in range(3):
                        if sum(values)-losses==303+q:
                            assert c==5+q and losses==2 and len(parts)==1


def source(swap,sign,seed):
    c = columns()
    c[5][0],c[5][1] = c[5][1],c[5][0]
    if swap:
        c[5][5],c[5][6] = c[5][6],c[5][5]
    a,b = (group_law(q,c[q]) for q in (3,5))
    assert sum(not x&y for x in a for y in b)==swap
    h = {q:checks(q,c[q]) for q in c}
    return Dense(h,sign,seed)


def truth(p):
    """Producer-only audit of all packet addresses on the two actual primes."""
    short = {}
    lengths = Counter()
    for q,sig,links in p.packets:
        lengths[q,len(sig)] += 1
        if len(sig)==5+q:
            assert not links and sig[-2:]==[1,p.last]
            short.setdefault(q,set()).update(abs(x) for x in sig[-5:-2])
    return short[3]&short[5],sorted(lengths.items())


def embed(forms,targets,rng):
    """Hide each torus in fresh affine coordinates fixing its actual controls."""
    piv = {1:(1,1)}
    def reduce(v,a=0):
        while v and v.bit_length() in piv:
            x,y = piv[v.bit_length()]
            v ^= x
            a ^= y
        return v,a
    for x,y in targets:
        v,a = reduce(x,y)
        assert v
        piv[v.bit_length()] = v,a
    for k in range(2,max(forms).bit_length()+1):
        if k not in piv:
            piv[k] = 1<<(k-1),rng.getrandbits(174)
    assert all(reduce(x)==(0,y) for x,y in targets)
    out = Counter()
    for x,n in Counter(forms).items():
        v,a = reduce(x)
        assert not v
        out[a] += n
    return out


def packet(q,seq,k,ctrl,rng,*,interior=False):
    """Full private tag and clause record inventory at this terminal packet."""
    p = Demands(k,spread=len(seq)-2,segments=0)
    if interior:
        # All comparison ports of the chosen middle packet are variable.
        # Redirect the local generator's unary header to a fresh pad.
        p.last = p.new(0)
        p.rows[9] = (p.last if k else -p.last,3,4)
        p.L += 2
    forms,_,indices,x = restricted(p,rng.getrandbits(64))
    def keep(j):
        owner = p.owner[j//2+1] if j<2*p.n else p.where[(j-2*p.n)//7]
        return owner and owner[0]==q
    labels = [f for f,j in zip(forms,indices,strict=True) if keep(j)]
    signals = list(zip(p.source,seq,strict=True))
    targets = [(x[j],ctrl[abs(i)]^int(i<0))
               for j,i in signals if j!=p.last]
    return embed(labels,targets,rng)


def check(swap,sign,joiner):
    seed = 97811+swap+4*sign
    p = source(swap,sign,seed)
    match,totals = truth(p)
    assert len(match)==3*(1-swap)
    print("source",sign,swap,sorted(match),totals)
    rng = Random(seed)
    ctrl = {i:rng.getrandbits(169) for i in range(1,p.start)}
    keep = {abs(p.mask[j]) for k in (5,6) for j in p.pools[k][-3:]}
    counts = Counter()
    for i in keep:
        counts[ctrl[i]] = counts[ctrl[i]^1] = 61
    used = Counter()
    for q,seq,links in p.packets:
        if not links and abs(seq[-3]) in keep:
            assert seq[-2:]==[1,p.last]
            counts.update(packet(q,seq,sign,ctrl,rng))
            used[q,len(seq)] += 1
    assert used=={(3,8):1,(3,23):1,(5,10):1,(5,25):1}
    # Add two interior packets with all shifts cut. The same three real
    # sites of one ordinary group occur on both, outside the short set.
    inner = {abs(p.mask[j]) for j in p.pools[10][40:43]}
    for q in (3,5):
        [seq] = [a for prime,a,_ in p.packets if prime==q and len(a)==40+2*q
                 and inner.issubset(map(abs,a))]
        assert p.last not in map(abs,seq)
        counts.update(packet(q,seq,sign,ctrl,rng,interior=True))
    for i in inner:
        counts[ctrl[i]] = counts[ctrl[i]^1] = 61
    keys = list(counts)
    rng.shuffle(keys)
    stats = {}
    answer,fixed = at_both({x:counts[x] for x in keys},joiner=joiner,stats=stats)
    print("received",stats,fixed)
    assert stats["controls"]==9 and sorted(ctrl[i]&-2 for i in match)==answer
    assert fixed==4*(1-sign)


if __name__=="__main__":
    plane()
    census()
    for swap,sign in product(range(2),repeat=2):
        check(swap,sign,sys.argv[1])
