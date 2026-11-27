"""Exact-arithmetic junction-tree rounding and a width-dependent palette spacer."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations
from math import ceil, factorial
from random import Random


def subsets(mask):
    current = mask
    while current:
        yield current
        current = (current-1) & mask
    yield 0


def spacer(m):
    counts = [1]
    for r in range(1, m+1):
        counts.append(r*counts[-1] + 2**(r-1))
    return counts


def extract(bags, parent, histograms):
    remaining = [dict(h) for h in histograms]
    compressed = []
    while any(remaining[0].values()):
        word, local = 0, []
        for i, bag in enumerate(bags):
            separator = 0 if i == 0 else bag & bags[parent[i]]
            a = next(a for a, n in remaining[i].items() if n and a&separator == word&separator)
            word |= a
            local.append(a)
        repeat = min(h[a] for h, a in zip(remaining, local))
        for i, a in enumerate(local):
            remaining[i][a] -= repeat
        compressed.append((word, repeat))
    assert not any(n for h in remaining for n in h.values())
    return compressed


def hereditary_control(rng, q):
    bags = [0b0000111, 0b0010110, 0b0101001, 0b1010100]
    parent = [-1, 0, 0, 1]
    potential = sorted({s for b in bags for s in subsets(b) if s.bit_count() >= 2})
    forbidden = {s for s in potential if rng.randrange(4) == 0}
    def allowed(a):
        return not any(a&f == f for f in forbidden)
    law = {a: rng.randrange(1, 8) for a in range(128) if allowed(a)}
    total = sum(law.values())
    moments = {}
    c = spacer(3)
    for b in bags:
        for u in subsets(b):
            target = Fraction(q*sum(n for a,n in law.items() if u&a == u), total)
            moments[u] = ceil(target) + c[3-u.bit_count()] * allowed(u)
    tables = []
    for b in bags:
        h = {a: sum((-1)**s.bit_count()*moments[a|s] for s in subsets(b^a)) for a in subsets(b)}
        assert all(n >= 0 and (not n or allowed(a)) for a, n in h.items())
        assert sum(h.values()) == q+c[-1]
        tables.append(h)
    layers = extract(bags, parent, tables)
    needs = [moments[1<<v]-c[2] for v in range(7)]
    for v, demand in enumerate(needs):
        bit = 1 << v
        excess = sum(n for a,n in layers if a&bit)-demand
        updated = []
        for a,n in layers:
            cut = min(n, excess) if a&bit else 0
            if cut:
                updated.append((a^bit, cut))
                excess -= cut
            if n > cut:
                updated.append((a,n-cut))
        assert excess == 0
        layers = updated
    assert all(allowed(a) and n>0 for a,n in layers)
    assert sum(n for a,n in layers) == q+c[-1]
    assert all(sum(n for a,n in layers if a>>i&1) == need for i, need in enumerate(needs))
    assert len(layers) <= 8*len(bags)+7
    return len(layers)


def round_circulation(arcs):
    """Round a balanced rational flow along undirected cycles of fractional arcs."""
    flow = dict(arcs)
    while True:
        adj = defaultdict(list)
        for (u,v), amount in flow.items():
            if amount.denominator != 1:
                adj[u].append((v,(u,v),1))
                adj[v].append((u,(u,v),-1))
        if not adj:
            break
        vertex = next(iter(adj))
        visit = {vertex: 0}
        walk, prev = [], None
        while True:
            v, edge, sign = next(step for step in adj[vertex] if step[1] != prev)
            walk.append((edge,sign))
            if v in visit:
                cycle = walk[visit[v]:]
                break
            visit[v] = len(walk)
            vertex, prev = v, edge
        change = min(ceil(flow[e])-flow[e] if s>0 else flow[e]-int(flow[e]) for e,s in cycle)
        for e,s in cycle:
            flow[e] += s*change
    excess = Counter()
    for (u,v), value in flow.items():
        assert value >= 0 and abs(value-arcs[u,v]) < 1
        excess[u] += value
        excess[v] -= value
    assert not any(excess.values())
    return {e:int(n) for e,n in flow.items()}


def heavy_control(bags, parent, law, q):
    total = sum(law.values())
    original = []
    for b in bags:
        h = Counter()
        for word, n in law.items():
            h[word&b] += Fraction(n*q,total)
        original.append(h)
    child = [[] for b in bags]
    sizes = [1]*len(bags)
    for i in reversed(range(1,len(bags))):
        child[parent[i]].append(i)
        sizes[parent[i]] += sizes[i]
    heavy = [max(kids,key=sizes.__getitem__) if kids else None for kids in child]
    rounded = [None]*len(bags)
    levels = [0]*len(bags)
    for first in range(len(bags)):
        if first and heavy[parent[first]] == first:
            continue
        incoming = parent[first]
        sep = (bags[first]&bags[incoming]) if first else 0
        dist = Counter()
        if first:
            for a,n in rounded[incoming].items():
                dist[a&sep] += n
        else:
            dist[0] = q
        start_level = levels[incoming]+1 if first else 1
        arcs = {('sink','source'):Fraction(q)}
        for s,n in dist.items():
            arcs['source',('sep',s)] = Fraction(n)
        path = []
        i = first
        while i is not None:
            path.append(i)
            levels[i] = start_level
            prev = path[-2] if len(path)>1 else None
            share = sep if prev is None else bags[i]&bags[prev]
            wanted = Counter()
            for a,n in original[i].items():
                wanted[a&share] += n
            state_mass = Counter()
            for a,n in original[i].items():
                s = a&share
                if prev is None:
                    parents = [(('sep',s),dist[s])]
                else:
                    parents = [((prev,b,'out'),v) for b,v in active.items() if b&share == s]
                for source,weight in parents:
                    flow = weight*n/wanted[s]
                    if flow:
                        arcs[source,(i,a,'in')] = flow
                        state_mass[a] += flow
                arcs[(i,a,'in'),(i,a,'out')] = state_mass[a]
            active = state_mass
            i = heavy[i]
        for a,n in active.items():
            arcs[(path[-1],a,'out'),'sink'] = n
        integer = round_circulation(arcs)
        for i in path:
            rounded[i] = {a:integer[(i,a,'in'),(i,a,'out')] for a in original[i]}
            tv = sum(abs(n-original[i][a]) for a,n in rounded[i].items())/2
            assert tv <= levels[i]*max(len(h) for h in original)/2
    layers = extract(bags,parent,rounded)
    assert sum(n for word,n in layers) == q
    assert all((word&bags[i]) in original[i] for word,n in layers for i in range(len(bags)))
    assert max(levels) <= sizes[0].bit_length()
    return layers


def sharpness(m):
    next_vertex, leaf_paths, edges = 0, [], set()
    def visit(prefix):
        nonlocal next_vertex
        r = m-len(prefix)
        if not r:
            leaf_paths.append(prefix)
            return
        sibs = list(range(next_vertex,next_vertex+r))
        next_vertex += r
        edges.update(combinations(sibs,2))
        for v in sibs:
            visit(prefix+[v])
    visit([])
    assert len(leaf_paths) == factorial(m)
    for a,b in combinations(leaf_paths,2):
        pair = next((u,v) for u,v in zip(a,b) if u!=v)
        assert tuple(sorted(pair)) in edges
    return len(leaf_paths)


if __name__ == '__main__':
    rng = Random(3016)
    compressed = sum(hereditary_control(rng,q) for q in (1,7,47,10**24+73) for _ in range(15))
    words = {a:rng.randrange(1,8) for a in range(1<<7) if a.bit_count()%2==0}
    bags = [7,22,41,84]
    counts = 0
    for q in (1,2,7,10**30+11):
        counts += len(heavy_control(bags,[-1,0,0,1],words,q))
    law = {0:3,3:1,5:1,6:1}
    for k in (1,5,2**79+1):
        # One exact local relation; odd target count sum is impossible on this support.
        result = heavy_control([7],[-1],law,3*k)
        assert all(a.bit_count()%2==0 for a,n in result)
        errors = [abs(sum(n for a,n in result if a>>j&1)-k) for j in range(3)]
        assert 1 <= max(errors) <= 2
        counts += len(result)
    print('trimmed terms in 60 multicolorings:', compressed, 'flow terms:', counts,
          'pairwise incompatible leaf patterns:', sharpness(5))
