"""Exact controls for coherent random-cluster preparation and native sign filters."""

from collections import Counter, defaultdict, deque
from fractions import Fraction as F
from itertools import combinations, product
from random import Random

from biased_binary_sections_of_the_ten_symbol_verifier import local_chart


def roots(n, edges):
    parent = list(range(n))
    def root(i):
        while i != parent[i]:
            i = parent[i]
        return i
    for i,j in edges:
        u,v = root(i), root(j)
        parent[max(u,v)] = min(u,v)
    return [root(i) for i in range(n)]


def bit(x,i):
    return x >> i & 1


def spin_weight(edges, x):
    w = F(1)
    for i,j,r in edges:
        if bit(x,i) != bit(x,j):
            w *= r
    return w


def bond_controls():
    n = 5
    edges = [(0,1,F(1,5)),(1,2,F(3,7)),(1,1,F(1,3)),(2,3,F(1,6)),
             (3,0,F(1,2)),(0,1,F(1,4))]
    # Site 4 is isolated, and both loops and parallel edges are present.
    prefixes = defaultdict(F)
    spins = Counter()
    Z = sum(spin_weight(edges,x) for x in range(1<<n))
    for bits in product((0,1),repeat=len(edges)):
        rs = roots(n,[(i,j) for b,(i,j,r) in zip(bits,edges) if b])
        c = len(set(rs))
        joint = F(1)
        for b,(i,j,r) in zip(bits,edges):
            joint *= 1-r if b else r
        for t in range(len(bits)+1):
            prefixes[bits[:t]] += (1<<c)*joint
        for x in range(1<<n):
            if any(bit(x,i)!=bit(x,rs[i]) for i in range(n)):
                continue
            spins[x] += joint
            conditional = F(1)
            for b,(i,j,r) in zip(bits,edges):
                if bit(x,i)==bit(x,j):
                    conditional *= 1-r if b else r
            assert spin_weight(edges,x)*conditional == joint
    assert sum(spins.values())==Z and all(spins[x]==spin_weight(edges,x) for x in spins)
    for pre,total in prefixes.items():
        rs = roots(n,[(i,j) for b,(i,j,r) in zip(pre,edges) if b])
        keys = sorted(set(rs))
        new = {v:t for t,v in enumerate(keys)}
        minor = [(new[rs[i]],new[rs[j]],r) for i,j,r in edges[len(pre):]]
        fixed = F(1)
        for b,(_,_,r) in zip(pre,edges):
            fixed *= 1-r if b else r
        assert total == fixed*sum(spin_weight(minor,x) for x in range(1<<len(keys)))
        if len(pre)<len(edges):
            assert prefixes[pre+(0,)]+prefixes[pre+(1,)]==total
    return len(prefixes),len(spins)


def mincut(n, edges, pins):
    """Unit-capacity edges, endpoint pins with a larger cut cost than all edges."""
    s,t = n,n+1
    graph = defaultdict(Counter)
    def arc(u,v,cap):
        graph[u][v] += cap
        graph[v][u] += 0
    for u,v in edges:
        arc(u,v,1)
        arc(v,u,1)
    for u,b in pins.items():
        arc(u,t,len(edges)+1) if b else arc(s,u,len(edges)+1)
    while True:
        parent = {s:None}
        queue = deque([s])
        while queue and t not in parent:
            u = queue.popleft()
            for v,cap in graph[u].items():
                if cap and v not in parent:
                    parent[v] = u
                    queue.append(v)
        if t not in parent:
            return sum(1<<i for i in range(n) if i not in parent)
        v = t
        while v!=s:
            u = parent[v]
            graph[u][v] -= 1
            graph[v][u] += 1
            v = u


def violated(edge,x):
    u,v,p = edge
    return bit(x,u)^bit(x,v)!=p


def compress(n, edges, gauge):
    """The old optimum plus the entering edge is a known small deletion set."""
    removed = [e for e in edges[:-1] if violated(e,gauge)]+edges[-1:]
    kept = [e for e in edges[:-1] if not violated(e,gauge)]
    endpoints = sorted({v for u,w,_ in removed for v in (u,w)})
    best = len(edges)+1
    for values in product((0,1),repeat=len(endpoints)):
        pins = {i:b^bit(gauge,i) for i,b in zip(endpoints,values)}
        candidate = mincut(n,[(u,v) for u,v,_ in kept],pins)^gauge
        assert all(bit(candidate,i)==b for i,b in zip(endpoints,values))
        cost = sum(violated(e,candidate) for e in edges)
        if cost<best:
            best,answer = cost,candidate
    return best,answer


def coefficients(clauses):
    out = Counter()
    for c in clauses:
        # Signed integers give signs of the forbidden spin at each site.
        for k in (1,2,3):
            for subset in combinations(c,k):
                sign = (-1)**sum(l<0 for l in subset)
                out[tuple(sorted(abs(l) for l in subset))] += sign
    return {s:v for s,v in out.items() if v}


def native_controls():
    rng = Random(58193)
    total = 0
    base = F(2,3)
    for _ in range(6):
        n = 5
        clauses = [tuple(i*rng.choice((-1,1)) for i in rng.sample(range(1,n+1),3))
                   for _ in range(8)]
        coeff = coefficients(clauses)
        edges,triple = [],[]
        for s,c in coeff.items():
            prefer_xor = int(c>0)
            if len(s)==3:
                triple.append((s,prefer_xor,abs(c)))
            else:
                u,v = (0,s[0]) if len(s)==1 else s
                edges.extend([(u,v,prefer_xor)]*abs(c))
        gauge = 0
        for j in range(1,len(edges)+1):
            k,gauge = compress(n+1,edges[:j],gauge)
            assert k == min(sum(violated(e,x) for e in edges[:j]) for x in range(1<<(n+1)))
        keep = [e for e in edges if not violated(e,gauge)]
        residual = [e for e in edges if violated(e,gauge)]
        L = sum(w for _,_,w in triple)
        norm_constant = None
        low = base**(k+L)
        for bits in range(1<<n):
            x = bits << 1  # zero anchor
            V = sum(all(bit(x,abs(l))==(l<0) for l in c) for c in clauses)
            defect = sum(violated(e,x) for e in residual)
            for s,parity,w in triple:
                defect += w*(sum(bit(x,i) for i in s)%2!=parity)
            base_cost = sum(violated(e,x) for e in keep)
            ratio = (base**4)**V/(base**(base_cost+defect))
            norm_constant = ratio if norm_constant is None else norm_constant
            assert ratio==norm_constant and base**defect>=low
            total += 1
    _,a,_ = local_chart(F(1,7))
    for u,v,z in product((0,1),repeat=3):
        failed = sum(not (a1 or a2 or a3) for a1,a2 in [(1-u,v),(u,1-v)] for a3 in (z,1-z))
        assert a**(2*failed) == (a*a)**(u!=v)
    return total


if __name__ == '__main__':
    prefixes,spins = bond_controls()
    print(f'{prefixes} bond prefix minors and both factorizations on {spins} spin words verified.')
    print(f'{native_controls()} native words passed integer gauge compression, filter and cost checks.')
