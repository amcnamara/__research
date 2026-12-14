"""The two equal-profile orders, tested from untyped normalized diagonals.

Use no between-terminal bridges. The two tiny final packets are recognized
even if a larger torus falls into several pieces. Binary addition is XOR.
"""
from collections import Counter
import networkx as nx

from counting_mixed_charge_degrees_on_affine_diagonals import splits, unmated
from hidden_charge_groups_from_repeated_plane_records import splits as join


def connected(q,h,u,joiner,stats):
    a,b,minimum,goal = {3:(5,1,12,918),5:(12,4,4,308)}[q]
    t = {x for x,n in h.items() if x>=2 and n==a and h.get(x^1)==b}
    g = nx.Graph()
    g.add_nodes_from(t)
    p = {x for x in u if h[x]>=minimum}
    count = 0
    for x,v,w in join(t,p if q==3 else u,p,joiner):
        g.add_edge(x,v)
        g.add_edge(x,w)
        count += 1
    selected = set()
    sizes = Counter()
    for component in nx.connected_components(g):
        part = component & t
        sizes[len(part)] += 1
        if len(part)==goal:
            selected.update(part)
    stats[q] = dict(candidates=len(p), joins=count, sizes=sorted(sizes.items()))
    return selected


def at_both(forms,*,joiner=None,stats=None):
    if stats is None:
        stats = {}
    h = Counter(forms)
    u = unmated(h)
    small = [connected(q,h,u,joiner,stats) for q in (3,5)]
    answer = []
    controls = [x for x,n in h.items() if x>=2 and x%2==0 and n==h.get(x^1)==61]
    for t in controls:
        a = [x for pair in splits(u,t) for x in pair]
        b = [x for pair in splits(u,t^1) for x in pair]
        if all(any(x^y in ends for x in a for y in b) for ends in small):
            answer.append(t)
    stats.update(controls=len(controls),forms=sum(h.values()),overlap=len(answer))
    return sorted(answer),sum(v==13 and h.get(x^1)==10 for x,v in h.items())


def read(forms,*,joiner=None):
    hits,fixed = at_both(forms,joiner=joiner)
    if len(hits) not in (0,3) or fixed not in (728,532):
        raise ValueError("outside the two calibrated alternatives")
    return (int(fixed==532),) if hits else (0,1)
