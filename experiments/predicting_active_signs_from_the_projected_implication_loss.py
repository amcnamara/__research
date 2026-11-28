"""Exact checks of the greatest right word and guard Hessian orientation."""

from collections import Counter, defaultdict
from itertools import combinations, product
from random import Random


def bit(x, i):
    return (x >> i) & 1


class Pinned:
    def __init__(self, n):
        self.n = n
        self.work, self.ab, self.ac, self.demands = [], [], [], []

    def packet(self, a, b, c):
        self.ab.append((a,b))
        self.ac.append((a,c))
        self.demands.append((b,c))

    def reached(self, a):
        zeros = {b for g,b in self.ab if not bit(a,g)}
        zeros |= {c for g,c in self.ac if bit(a,g)}
        incoming = defaultdict(list)
        for g,b,c in self.work:
            tail, head = (b,c) if bit(a,g) else (c,b)
            incoming[head].append(tail)
        pending = list(zeros)
        while pending:
            for x in incoming[pending.pop()]:
                if x not in zeros:
                    zeros.add(x)
                    pending.append(x)
        return zeros

    def loss(self, a):
        zeros = self.reached(a)
        return sum(b in zeros and c in zeros for b,c in self.demands)

    def tables(self):
        neighbors = defaultdict(set)
        seeds = defaultdict(set)
        guard = defaultdict(set)
        for g,b,c in self.work:
            neighbors[b].add(c)
            neighbors[c].add(b)
            guard[b].add(g)
            guard[c].add(g)
        assert all(len(nbrs) <= 1 for nbrs in neighbors.values())
        for g,site in self.ab+self.ac:
            seeds[site].add(g)
        result = []
        for b,c in self.demands:
            seen = {b,c} | neighbors[b] | neighbors[c]
            scope = sorted(set().union(*(seeds[r] | guard[r] for r in seen)))
            values = []
            for local in range(1 << len(scope)):
                a = sum(bit(local,j) << i for j,i in enumerate(scope))
                zeros = self.reached(a)
                values.append(int(b in zeros and c in zeros))
            result.append((scope, values))
        return result


def table_value(table, word):
    scope, values = table
    return values[sum(bit(word,i) << j for j,i in enumerate(scope))]


def costs(tables):
    shared = defaultdict(list)
    for tab in tables:
        for pair in combinations(tab[0],2):
            shared[pair].append(tab)
    result = {}
    for (i,j), tabs in shared.items():
        exterior = sorted(set().union(*(set(t[0]) for t in tabs)) - {i,j})
        delta = []
        for x in range(1 << len(exterior)):
            base = sum(bit(x,k)<<idx for k,idx in enumerate(exterior))
            v0, vi, vj, vij = [sum(table_value(t, base|s) for t in tabs)
                               for s in (0,1<<i,1<<j,(1<<i)|(1<<j))]
            delta.append(v0+vij-vi-vj)
        result[i,j] = max(0,max(delta)), max(0,-min(delta))
    return result


def orient(n, pairs):
    graph = defaultdict(list)
    for (i,j),(p,q) in pairs.items():
        if p and q:
            return None
        if p or q:
            graph[i].append((j,int(p != 0)))
            graph[j].append((i,int(p != 0)))
    spins = {}
    for i in range(n):
        if i in spins:
            continue
        spins[i] = 0
        queue = [i]
        while queue:
            u = queue.pop()
            for v,d in graph[u]:
                t = spins[u]^d
                if v in spins and spins[v] != t:
                    return None
                if v not in spins:
                    spins[v] = t
                    queue.append(v)
    return sum(v<<i for i,v in spins.items())


def check_tables(f, full):
    tabs = f.tables()
    values = [f.loss(a) for a in range(1<<f.n)]
    pairs = costs(tabs)
    gau = orient(f.n,pairs)
    assert all(t == sum(table_value(tab,a) for tab in tabs) for a,t in enumerate(values))
    mask = (1<<f.n)-1
    for a,t in enumerate(values):
        if not full and a % 11:
            continue
        for g in range(mask+1):
            if not full and g % 13:
                continue
            cross = sum(cost[bit(g,i)^bit(g,j)] for (i,j),cost in pairs.items()
                        if bit(a^g,i) != bit(a^g,j))
            assert values[g]+values[g^mask] - t-values[a^mask] <= cross
    if full:
        for (i,j),(p,q) in pairs.items():
            mixed = [values[z]+values[z^(1<<i)^(1<<j)]-values[z^(1<<i)]-values[z^(1<<j)]
                     for z in range(mask+1) if not bit(z,i) and not bit(z,j)]
            assert (p,q) == (max(0,max(mixed)),max(0,-min(mixed)))
        exact = [g for g in range(mask+1)
                 if all(not v[bit(g,i)^bit(g,j)] for (i,j),v in pairs.items())]
        assert (gau is None) == (not exact)
        assert gau is None or gau in exact
    return values, gau


def random_controls():
    rng = Random(76276)
    total = 0
    for _ in range(24):
        f = Pinned(4)
        for j in (0,1):
            f.work.append((rng.randrange(4),2*j,2*j+1))
        # Duplicate work edges with independent guards and allow arbitrary
        # demand crossings. Even both directed arcs may be active.
        f.work.append((rng.randrange(4),0,1))
        f.ab.extend((rng.randrange(4),rng.choice((0,2))) for _ in range(4))
        f.ac.extend((rng.randrange(4),rng.choice((1,3))) for _ in range(4))
        f.demands.extend((b,c) for b,c in product((0,2),(1,3)))
        for a in range(16):
            allowed = []
            for right in range(16):
                work_fail = any(bit(a,g) == bit(right,b) == (1-bit(right,c)) for g,b,c in f.work)
                seed_fail = (any(not bit(a,g) and bit(right,b) for g,b in f.ab) or
                             any(bit(a,g) and bit(right,c) for g,c in f.ac))
                if not work_fail and not seed_fail:
                    allowed.append(right)
            zeros = f.reached(a)
            best = sum(1<<r for r in range(4) if r not in zeros)
            assert best in allowed and all(t & ~best == 0 for t in allowed)
            def demand_cost(x):
                return sum(not bit(x,b) and not bit(x,c) for b,c in f.demands)
            assert f.loss(a) == demand_cost(best) == min(map(demand_cost,allowed))
            total += 1
        check_tables(f,True)
    print(f"{total} pinned reachability problems vs all 16 right words; 6,144 rectangle comparisons")


def make_bundles(n, groups):
    f = Pinned(n)
    site = 0
    for center, leaves in groups:
        b, c = site, site+1
        site += 2
        f.work.append((center,b,c))
        for a in leaves:
            f.packet(a,b,site)
            f.packet(a,site+1,c)
            site += 2
    return f


def bundle_controls():
    f = make_bundles(4, [(0,(1,2,3))])
    values, gauge = check_tables(f,True)
    assert gauge is not None and values[gauge] == values[15^gauge] == 0
    assert sum(t*(-1)**a.bit_count() for a,t in enumerate(values)) != 0
    for a,t in enumerate(values):
        assert t == 3*int(len({1-bit(a,0),bit(a,1),bit(a,2),bit(a,3)}) > 1)
    n = 10
    groups = [(i,tuple((i+j)%n for j in (1,3,5))) for i in range(n)]
    g = make_bundles(n,groups)
    vals = [g.loss(a) for a in range(1<<n)]
    for a,v in enumerate(vals):
        assert v == sum(3*int(len({1-bit(a,i),*(bit(a,j) for j in parts)})>1) for i,parts in groups)
    pairs = costs(g.tables())
    y = orient(n,pairs)
    assert y is not None and vals[y] == vals[((1<<n)-1)^y] == 0
    assert vals[0] == vals[-1] == 3*n
    # Coefficients of the full raw objectives, scaled by four. A work row
    # contributes + on each pair, a three-face packet contributes - on each.
    full = Counter()
    for i,parts in groups:
        tri = (i,('b',i),('c',i))
        for edge in combinations(tri,2):
            full[frozenset(edge)] += 1
        for j in parts:
            for packet in ((j,('b',i),('hatc',i,j)), (j,('hatb',i,j),('c',i))):
                for edge in combinations(packet,2):
                    full[frozenset(edge)] -= 1
    assert all(full[frozenset(e)]>0 for i,parts in groups for e in combinations((i,('b',i),('c',i)),2))
    print("quartic projected coefficient; 1,024 ten-guard losses; recovered both perfect words on 190 rows")


def symmetric_controls():
    f = Pinned(3)
    f.work = [(1,2,3), (0,6,7)]
    for term in [(0,0,3), (2,2,7), (2,4,3), (1,6,1)]:
        f.packet(*term)
    vals, raw_orientation = check_tables(f,True)
    assert vals == [3,1,0,1,1,0,2,2] and raw_orientation is None
    raw_pairs = costs(f.tables())
    assert raw_pairs[0,2] == (1,1)
    symmetric = [(scope,[x+tab[~j] for j,x in enumerate(tab)]) for scope,tab in f.tables()]
    pair_costs = costs(symmetric)
    y = orient(3,pair_costs)
    assert y in (2,5) and vals[y] == vals[7^y] == 0
    for i in range(8):
        value = sum(table_value(t,i) for t in symmetric)
        assert value == vals[i]+vals[7^i] == 2*(bit(i,0)==bit(i,1))+3*(bit(i,1)==bit(i,2))
    for ij, price in pair_costs.items():
        assert all(h <= 2*r for h,r in zip(price,raw_pairs[ij]))
    print("14-row symmetric profile recovered exact active signs absent from every raw-profile gauge")


if __name__ == '__main__':
    random_controls()
    bundle_controls()
    symmetric_controls()
