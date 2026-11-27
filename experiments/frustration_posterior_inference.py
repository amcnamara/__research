"""Finite controls for finding a balanced signed strand graph and inferring its bit."""

from collections import defaultdict, deque
from fractions import Fraction
from itertools import combinations, product
from math import prod


def gauge(vertices, edges):
    neighbors = {v: [] for v in vertices}
    for u, v, sign in edges:
        if u in neighbors and v in neighbors:
            neighbors[u].append((v, sign))
            neighbors[v].append((u, sign))
    phase = {}
    for root in neighbors:
        if root in phase:
            continue
        phase[root] = 0
        todo = [root]
        while todo:
            i = todo.pop()
            for j, sign in neighbors[i]:
                value = phase[i] ^ sign
                if j in phase and phase[j] != value:
                    return None
                if j not in phase:
                    phase[j] = value
                    todo.append(j)
    return phase


def cut(outside, adj, labels):
    # Unit-vertex cut with integer residual capacities, terminals -2 and -1.
    cap = defaultdict(dict)
    infinity = len(outside) + 1

    def arc(a, b, value):
        cap[a][b] = cap[a].get(b, 0) + value
        cap[b].setdefault(a, 0)

    for v in outside:
        arc(2*v, 2*v+1, 1)
    for u, v in adj:
        arc(2*u+1, 2*v, infinity)
        arc(2*v+1, 2*u, infinity)
    for v, label in labels:
        if label:
            arc(2*v+1, -1, infinity)
        else:
            arc(-2, 2*v, infinity)
    while True:
        parent = {-2: None}
        todo = deque([-2])
        while todo and -1 not in parent:
            a = todo.popleft()
            for b, value in cap[a].items():
                if value > 0 and b not in parent:
                    parent[b] = a
                    todo.append(b)
        if -1 not in parent:
            return {v for v in outside if 2*v in parent and 2*v+1 not in parent}
        b = -1
        while b != -2:
            a = parent[b]
            cap[a][b] -= 1
            cap[b][a] += 1
            b = a


def deletion(n, edges, budget):
    old = set()
    for last in range(n):
        trial = sorted(old | {last})
        outside = set(range(last+1)) - set(trial)
        sub = [(a,b,s) for a,b,s in edges if max(a,b) <= last]
        phase = gauge(outside, sub)
        assert phase is not None
        adj = [(a,b) for a,b,_ in sub if a in outside and b in outside]
        for state in product((-1,0,1), repeat=len(trial)):
            fixed = dict(zip(trial, state))
            removed = {i for i,j in fixed.items() if j == -1}
            if len(removed) > budget:
                continue
            labels = set()
            for a, b, s in sub:
                if a in removed or b in removed or (a in outside and b in outside):
                    continue
                if a in fixed and b in fixed:
                    if fixed[a] ^ fixed[b] != s:
                        break
                else:
                    if b in fixed:
                        a, b = b, a
                    labels.add((b, fixed[a] ^ s ^ phase[b]))
            else:
                new = removed | cut(outside, adj, labels)
                if len(new) <= budget:
                    old = new
                    break
        else:
            return None
    return old


def weighted_control():
    n = 6
    edges = [(0,1,0),(0,2,0),(1,2,1),(0,3,0),(0,4,1),(3,4,0),(1,5,0)]
    hit = deletion(n, edges, 1)
    assert hit == {0}
    phase = gauge(set(range(n))-hit, edges)
    fields = [Fraction(3,2), Fraction(1,4), 2, 1, 4, Fraction(1,3)]
    partitions = [0,0]
    branches = [0,0]
    for z in product(range(2), repeat=n):
        expected = prod(x**i for x,i in zip(fields,z)) * prod(3**int(z[u]^z[v] == s) for u,v,s in edges)
        partitions[z[3]] += expected
        y = [x ^ phase.get(i,0) for i,x in enumerate(z)]
        score = prod(x**(j ^ phase.get(i,0)) for i,(x,j) in enumerate(zip(fields,y)))
        for a,b,s in edges:
            if a not in hit and b not in hit:
                assert phase[a] ^ phase[b] == s
                score *= 3**int(y[a] == y[b])
            else:
                score *= 3**int(y[a]^y[b] == s^phase.get(a,0)^phase.get(b,0))
        branches[y[3]^phase[3]] += score
    assert branches == partitions
    return Fraction(partitions[1],sum(partitions))


if __name__ == "__main__":
    checked = 0
    for signs in product((-1,0,1), repeat=6):
        edges = [(a,b,s) for (a,b),s in zip(combinations(range(4),2),signs) if s >= 0]
        optimum = next(k for k in range(5) if any(gauge(set(range(4))-set(h), edges) is not None
                       for h in combinations(range(4),k)))
        for k in range(optimum+1):
            found = deletion(4, edges, k)
            assert (found is None) == (k < optimum)
            if found is not None:
                assert len(found) <= k and gauge(set(range(4))-found,edges) is not None
        checked += 1
    print("signed graphs checked against exhaustive deletion, mixed-field marginal", checked, weighted_control())
