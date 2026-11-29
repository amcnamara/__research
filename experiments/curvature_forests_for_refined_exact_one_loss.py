"""Recover a ternary phase from a neutral forest on a received planar incidence."""

from collections import Counter
from fractions import Fraction
from heapq import heapify, heappop, heappush

import networkx as nx

from exact_one_on_triangular_refinements import incidence_index, propagate


def neutral_forest(edges, charge):
    """Goemans–Williamson growth with unit costs, followed by zero-flow pruning."""
    parent = list(range(len(charge)))
    balance = list(charge)
    slack = [Fraction(1)] * len(edges)
    chosen = []
    dual = Fraction()

    def root(x):
        while x != parent[x]:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    while any(balance):
        active = sum(q != 0 for q in balance)
        growth = []
        best = None
        for j,(a,b) in enumerate(edges):
            a,b = root(a),root(b)
            rate = int(bool(balance[a]))+int(bool(balance[b])) if a != b else 0
            growth.append(rate)
            if rate:
                candidate = (slack[j]/rate,j,a,b)
                if best is None or candidate < best:
                    best = candidate
        if best is None:
            raise ValueError("a connected component has nonzero total charge")
        step,j,a,b = best
        dual += active*step
        for i,rate in enumerate(growth):
            if rate:
                slack[i] -= step*rate
        chosen.append(j)
        parent[b] = a
        balance[a] = (balance[a]+balance[b])%3
        balance[b] = 0

    adjustment = forest_flow(edges,charge,chosen)
    assert len(adjustment) <= 2*dual
    return adjustment,dual


def forest_flow(edges,charge,chosen):
    # An edge survives precisely if the charge on one of its two tree pieces is nonzero.
    adjacent = [[] for _ in charge]
    for j in chosen:
        a,b = edges[j]
        adjacent[a].append((b,j))
        adjacent[b].append((a,j))
    seen = set()
    total = list(charge)
    adjustment = {}
    for start in range(len(charge)):
        if start in seen:
            continue
        seen.add(start)
        order = [(start,None,None)]
        for v,_,_ in order:
            for u,j in adjacent[v]:
                if u not in seen:
                    seen.add(u)
                    order.append((u,v,j))
        for v,p,j in reversed(order[1:]):
            if total[v]:
                adjustment[j] = (-total[v] if v==edges[j][0] else total[v])%3
            total[p] = (total[p]+total[v])%3
        assert total[start]==0
    return adjustment


def minimum_neutral_forest(edges,charge):
    """Subset Steiner DP and neutral partition, exponential in charged vertices."""
    terminals = [i for i,x in enumerate(charge) if x]
    if not terminals:
        return {}
    if sum(charge)%3:
        raise ValueError("nonzero total charge")
    neighbors = [[] for _ in charge]
    for j,(a,b) in enumerate(edges):
        neighbors[a].append((b,j))
        neighbors[b].append((a,j))
    size = len(charge)
    infinity = 3*(len(edges)+1)
    trees, derivations = {}, {}
    parts = {0:(0,0)}
    full = (1<<len(terminals))-1
    for mask in range(1,full+1):
        dist, step = [infinity]*size, [None]*size
        first = mask & -mask
        if first == mask:
            dist[terminals[first.bit_length()-1]] = 0
        else:
            sub = (mask-1)&mask
            while sub:
                if sub & first:
                    for v,(a,b) in enumerate(zip(trees[sub],trees[mask^sub])):
                        if a+b < dist[v]:
                            dist[v],step[v] = a+b,(sub,)
                sub = (sub-1)&mask
        heap = [(d,v) for v,d in enumerate(dist) if d<infinity]
        heapify(heap)
        while heap:
            d,v = heappop(heap)
            if dist[v] != d:
                continue
            for u,j in neighbors[v]:
                if d+1<dist[u]:
                    dist[u],step[u] = d+1,(v,j)
                    heappush(heap,(d+1,u))
        trees[mask],derivations[mask] = dist,step
        if sum(charge[v] for i,v in enumerate(terminals) if mask>>i & 1)%3 == 0:
            best = (min(dist),mask)
            sub = (mask-1)&mask
            while sub:
                if sub&first and sub in parts and mask^sub in parts:
                    best = min(best,(min(trees[sub])+parts[mask^sub][0],sub))
                sub = (sub-1)&mask
            parts[mask] = best
    chosen = set()
    tasks = []
    remaining = full
    while remaining:
        _,sub = parts[remaining]
        tasks.append((sub,min(range(size),key=trees[sub].__getitem__)))
        remaining ^= sub
    while tasks:
        mask,v = tasks.pop()
        move = derivations[mask][v]
        if move is None:
            continue
        if len(move)==1:
            sub, = move
            tasks.extend(((sub,v),(mask^sub,v)))
        else:
            u,j = move
            chosen.add(j)
            tasks.append((mask,u))
    forest = nx.utils.UnionFind(range(size))
    selected = []
    for j in sorted(chosen):
        a,b = edges[j]
        if forest[a]!=forest[b]:
            forest.union(a,b)
            selected.append(j)
    out = forest_flow(edges,charge,selected)
    assert len(out)==parts[full][0]
    return out


class PlanePhase:
    """The rotation, dual graph and charges come solely from the numbered raw rows."""

    def __init__(self,rows,*,simple_dual=True):
        self.rows = tuple(tuple(row) for row in rows)
        m = self.m = len(rows)
        incidence = incidence_index(rows)
        if (not m or set(incidence)!=set(range(m)) or any(len(js)!=3 for js in incidence.values())
                or any(len(set(row))!=3 or len(row)!=3 for row in rows)):
            raise ValueError("expected a numbered proper cubic incidence")
        g = nx.Graph((v,m+j) for j,row in enumerate(rows) for v in row)
        planar, emb = nx.check_planarity(g)
        if not planar or not nx.is_connected(g):
            raise ValueError("expected a connected plane support")
        seen = set()
        side = {}
        self.faces = []
        for a,b in emb.edges:
            if (a,b) not in seen:
                face = tuple(emb.traverse_face(a,b,seen))
                if len(set(face))!=len(face):
                    raise ValueError("facial boundary is not simple")
                for i,v in enumerate(face):
                    side[v,face[(i+1)%len(face)]] = len(self.faces)
                self.faces.append(face)
        self.links = []
        self.dual_edges = []
        self.charge = [0]*len(self.faces)
        for j in range(m):
            w = m+j
            for offset,b in enumerate(emb.neighbors_cw_order(w)):
                left,right = side[w,b],side[b,w]
                self.links.append((w,b,offset))
                self.dual_edges.append((left,right))
                self.charge[left] += offset
                self.charge[right] -= offset
        if (any(a==b for a,b in self.dual_edges) or
                (simple_dual and len({tuple(sorted(e)) for e in self.dual_edges})!=len(self.dual_edges))):
            raise ValueError("expected a simplicial dual triangulation")
        self.charge = [x%3 for x in self.charge]
        assert any(all(q==(sign*(len(f)//2))%3 for q,f in zip(self.charge,self.faces))
                   for sign in (1,-1))

    def certified_corners(self, clean=None):
        incident = incidence_index(self.rows)
        certified = Counter()
        for f in self.faces:
            if len(f)!=6:
                continue
            corners = [v for v in f if v < self.m]
            central = [w-self.m for w in f if w>=self.m]
            if clean is not None and any(j not in clean for j in central):
                continue
            nearby = {i for j in central for v in self.rows[j] for i in incident[v]}
            local = [self.rows[i] for i in nearby if clean is None or i in clean]
            if propagate(local,incidence_index(local),dict.fromkeys(corners,0)) is None:
                certified.update(corners)
        return certified

    def uncovered(self):
        certified = self.certified_corners()
        return sum(certified[b]<2 for b in range(self.m))

    def integrate(self,adjustment):
        neighbors = [[] for _ in range(2*self.m)]
        for j,(w,b,offset) in enumerate(self.links):
            value = (offset+adjustment.get(j,0))%3
            neighbors[w].append((b,value))
            neighbors[b].append((w,-value))
        potential = {0:0}
        order = [0]
        for p in order:
            for t,delta in neighbors[p]:
                expected = (potential[p]+delta)%3
                if t not in potential:
                    order.append(t)
                    potential[t] = expected
                elif potential[t] != expected:
                    raise ValueError("corrected shifts have a nonzero period")
        return tuple(potential[i] for i in range(2*self.m))

    def from_bits(self,bits):
        votes = [[] for _ in range(self.m)]
        positions = {w:(-offset)%3 for w,b,offset in self.links if bits[b]}
        white = tuple(positions.get(w,0) for w in range(self.m,2*self.m))
        for w,b,offset in self.links:
            votes[b].append((white[w-self.m]+offset)%3)
        black = tuple(max(range(3),key=v.count) for v in votes)
        return black+white

    def cost(self,phases):
        return sum((phases[b]-phases[w]-offset)%3!=0 for w,b,offset in self.links)

    def projected(self,phases):
        candidates = [tuple(int(x==tag) for x in phases[:self.m]) for tag in range(3)]
        return min(candidates,key=self.loss)

    def loss(self,bits):
        return sum(sum(bits[v] for v in row)!=1 for row in self.rows)

    def approximate(self):
        flow,lb = neutral_forest(self.dual_edges,self.charge)
        phases = self.integrate(flow)
        bits = self.projected(phases)
        assert self.cost(phases) == len(flow) and 3*self.loss(bits) <= 2*len(flow)
        return bits,len(flow),lb


def two_layer_word(mesh,lo):
    """Satisfy any two consecutive radial layers on an even cone of adequate radius."""
    if lo<0 or lo+2>=mesh.k:
        raise ValueError("expected an interior band")
    d = len(mesh.faces)
    half = d//2
    marks = {}
    if lo==0:
        active = set()
        for p in range(half):
            if (p-1)%half not in active and (p+1)%half not in active:
                active.add(p)
        for p in range(half):
            marks[2*p,0,0] = int(p in active)
            if p not in active:
                tip = 0 if (p+1)%half in active else 1
                marks[2*p,1,tip] = 1
    else:
        for p in range(half):
            for i in range(lo+2):
                marks[2*p,lo+1,i] = int(i%2==0)
            for i in range(lo):
                marks[2*p,lo-1,i] = 1
                marks[2*p+1,lo,i] = int((lo-1-i)%2==0)
    for t in (lo,lo+1):
        for p in range(half):
            odd = 2*p+1
            for i in range(t+1):
                left = (odd,t,i-1) if i else ((odd+1)%d,t,t)
                right = (odd,t,i) if i<t else (odd-1,t,0)
                new = 1-marks.get(left,0)-marks.get(right,0)
                assert new in (0,1)
                marks[odd,t+1,i] = new
    return tuple(marks.get((f,i+j+down,i),0) for f,i,j,down,_ in mesh.sites)
