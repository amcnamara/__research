"""Compare occurrence weights, exact guard separation, and vertex-cover stages."""

from collections import Counter
from fractions import Fraction
from heapq import heappop, heappush
from itertools import combinations, product
from random import Random

from short_cycle_clauses_for_left_switches import negative_cycles, activators


def signed_distance(edges, weights, n):
    adj = [[] for _ in range(2*n)]
    for (u, v, s, _, _), w in zip(edges, weights):
        for b in (0, 1):
            a, c = 2*u+b, 2*v+(b^s)
            adj[a].append((c,w))
            adj[c].append((a,w))
    best = float('inf')
    for v in range(n):
        root = 2*v
        heap = [(0,root)]
        dist = {root:0}
        while heap:
            cost, u = heappop(heap)
            if dist[u] != cost or cost >= best:
                continue
            if u == root+1:
                best = cost
                break
            for j, w in adj[u]:
                if cost+w < dist.get(j,float('inf')):
                    dist[j] = cost+w
                    heappush(heap,(cost+w,j))
    return best


def sep(edges, positive, n):
    polars = Counter((i,b) for _,_,_,i,b in edges)
    vars_ = sorted({i for (i,b),count in polars.items()
                    if count > 1 and 0 < positive[i] < 1})
    def weight(i,b):
        return 1-positive[i] if b else positive[i]
    for pick in product((-1,0,1), repeat=len(vars_)):
        selected = dict(zip(vars_,pick))
        overhead = sum(weight(i,b) for i,b in selected.items() if b >= 0)
        if overhead >= 1:
            continue
        keep, costs = [], []
        for edge in edges:
            _,_,_,i,b = edge
            if weight(i,b) == 1 or selected.get(i,b) != b:
                continue
            keep.append(edge)
            costs.append(0 if i in selected else weight(i,b))
        if overhead + signed_distance(keep,costs,n) < 1:
            return True
    return False


def trial():
    rng = Random(59821)
    cases = deep = 0
    for _ in range(240):
        n = 5
        edges = [(u,v,rng.randrange(2),rng.randrange(4),rng.randrange(2))
                 for u,v in rng.sample(list(combinations(range(n),2)),8)]
        positive = [Fraction(rng.randrange(7),6) for _ in range(4)]
        w = [1-positive[i] if b else positive[i] for _,_,_,i,b in edges]
        distinct = occurrence = float('inf')
        for cycle in negative_cycles(edges,len(edges)):
            occurrence = min(occurrence,sum(w[e] for e in cycle))
            need = activators(edges,cycle)
            if need is not None:
                distinct = min(distinct,sum(1-positive[i] if b else positive[i] for i,b in need.items()))
        assert signed_distance(edges,w,n) == occurrence
        assert sep(edges,positive,n) == (distinct < 1)
        bound = max(Counter(i for _,_,_,i,_ in edges).values())
        if distinct < Fraction(1,bound):
            assert occurrence < 1
            deep += 1
        if occurrence < 1:
            assert distinct < 1
        cases += 1
    return cases,deep


def cover_stages():
    # All compatible negative simple cycles correspond to a choice of paths in
    # the stage chain. Walk those actual paths and check their vertex degrees,
    # signs, and paid colors against the optimum independently.
    pairs = list(combinations(range(4),2))
    checked = cycles = 0
    for mask in range(1,1<<len(pairs)):
        base = [pair for i,pair in enumerate(pairs) if mask>>i & 1]
        seen = {0}
        for _ in range(4):
            for pair in base:
                if seen.intersection(pair):
                    seen.update(pair)
        if len(seen) != 4:
            continue
        opt = min(s.bit_count() for s in range(16)
                  if all(s & (1<<u | 1<<v) for u,v in base))
        links = []
        options = []
        for j, pair in enumerate(base):
            entrance, exit_ = 6*j, 6*j+1
            paths = []
            for pos, color in enumerate(pair):
                a, b = entrance+2+2*pos, entrance+3+2*pos
                paths.append([(entrance,a,0,None), (a,b,0,color), (b,exit_,0,None)])
            options.append(paths)
            if j:
                links.append((entrance-5,entrance,0,None))
        links.append((6*(len(base)-1)+1,0,1,None))
        achieved = len(base)
        for choice in product((0,1),repeat=len(base)):
            circuit = links + [edge for paths,k in zip(options,choice) for edge in paths[k]]
            degrees = Counter(a for u,v,_,_ in circuit for a in (u,v))
            assert set(degrees.values()) == {2}
            assert sum(negative for _,_,negative,_ in circuit) == 1
            colors = {c for _,_,_,c in circuit if c is not None}
            achieved = min(achieved,len(colors))
            cycles += 1
        assert achieved == opt
        checked += 1
    return checked,cycles


if __name__ == '__main__':
    print('Separation cases and deep violations:', *trial())
    print('Connected source graphs and negative choice cycles:', *cover_stages())
