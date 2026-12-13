"""Exact sector sizes and deterministic unranking on received open paths.

The signed elimination step specializes Chan (FOCS 2013, Lemma 4.4).
Select the first tight lower and upper bounds simultaneously. Only original
nonnegative conditional sums enter unranking or the thermal sampler.
"""
from bisect import bisect_left, bisect_right
from collections import Counter
from dataclasses import dataclass
from itertools import accumulate
from math import prod

import networkx as nx

from pricing_open_implication_paths_at_a_numbered_prism_marker import (
    PathGeometry, members,
)


def _limit(x, lhs, rhs):
    """lhs <= rhs is either x >= L(y) or x < U(y), with y != x."""
    (_,f),(i,g) = (lhs,rhs) if lhs[0]==x else (rhs,lhs)
    rising = f[0]<=f[-1]
    h = f if rising else f[::-1]
    bisect = bisect_right if lhs[0]==x else bisect_left
    cuts = tuple(bisect(h,t) for t in g)
    if not rising:
        cuts = tuple(len(f)-t for t in cuts)
    upper = (lhs[0]==x)==rising
    return upper,i,cuts


def _bounds(x, n, incident):
    by = ({},{})
    for lhs,rhs in incident:
        upper,i,f = _limit(x,lhs,rhs)
        k = i,f[0]<=f[-1]
        table = by[upper]
        if k in table:
            f = tuple(map(min if upper else max,f,table[k]))
        table[k] = f
    # If a side is empty, represent the endpoint by a constant unary.
    j,w = next((i if i!=x else k,len(f if i!=x else g))
               for (i,f),(k,g) in incident)
    low,high = [[(i,f) for (i,rise),f in b.items()] for b in by]
    return low or [(j,(0,)*w)], high or [(j,(n,)*w)]


def _le(left,right,strict):
    return ((left[0],tuple(t+1 for t in left[1])) if strict else left),right


def _first(bounds,upper):
    for j,b in enumerate(bounds):
        yield b,tuple(_le(b,c,i<j) if upper else _le(c,b,i<j)
                      for i,c in enumerate(bounds) if i!=j)


def _integrate(w,conditions,stats):
    """Consume a private dict of integer tables. Table values are immutable."""
    stats['calls']+=1
    rest = []
    degree = Counter()
    for lhs,rhs in conditions:
        i,f = lhs
        j,g = rhs
        if min(f[0],f[-1])>max(g[0],g[-1]):
            return 0
        if max(f[0],f[-1])<=min(g[0],g[-1]):
            continue
        if i==j:
            stats['diagonal']+=1
            w[i] = tuple(v if a<=b else 0 for v,a,b in zip(w[i],f,g))
        else:
            rest.append((lhs,rhs))
            degree[i]+=1
            degree[j]+=1
    if any(not any(f) for f in w.values()):
        return 0
    scalar = prod(sum(w.pop(i)) for i in tuple(w) if not degree[i])
    if not rest or not scalar:
        return scalar
    x = min(w,key=degree.get)
    touched,other = [],[]
    for edge in rest:
        (touched if x in (edge[0][0],edge[1][0]) else other).append(edge)
    other = tuple(other)
    prefix = tuple(accumulate(w.pop(x),initial=0))
    lo,hi = _bounds(x,len(prefix)-1,touched)
    stats['max lower'] = max(stats['max lower'],len(lo))
    stats['max upper'] = max(stats['max upper'],len(hi))
    total = 0
    for left,ls in _first(lo,False):
        i,f = left
        for right,hs in _first(hi,True):
            j,g = right
            test = other+ls+hs+(_le(left,right,True),)
            if i==j:
                h = tuple(prefix[b]-prefix[a] if a<b else 0 for a,b in zip(f,g))
                total += _integrate({**w,i:tuple(a*b for a,b in zip(w[i],h))},test,stats)
            else:
                stats['differences']+=1
                for v,a,sign in ((j,g,1),(i,f,-1)):
                    h = tuple(c*prefix[t] for c,t in zip(w[v],a))
                    if any(h):
                        total += sign*_integrate({**w,v:h},test,stats)
    return scalar*total


def mass(weights,comparisons,stats=None):
    """Sum product of signed integer weights under monotone table comparisons.

    Variables have indices 0,...,d-1. Each ((i,f),(j,g)) means f[x_i]<=g[x_j].
    Each table can rise or fall independently. The weights need not be monotone.
    """
    w = {i:tuple(v) for i,v in enumerate(weights)}
    if any(not a or any(not isinstance(t,int) for t in a) for a in w.values()):
        raise ValueError("nonempty integer weight tables required")
    edges = tuple(((i,tuple(f)),(j,tuple(g))) for (i,f),(j,g) in comparisons)
    for edge in edges:
        for i,f in edge:
            if (i not in w or len(f)!=len(w[i]) or any(not isinstance(t,int) for t in f)
                    or not (all(a<=b for a,b in zip(f,f[1:]))
                            or all(a>=b for a,b in zip(f,f[1:])))):
                raise ValueError("invalid monotone comparison")
    return _integrate(w,edges,Counter() if stats is None else stats)


@dataclass(frozen=True)
class Section:
    bit: int
    active: frozenset
    required: int
    free: int
    scalar: int
    weights: tuple
    size: int

def orbit_cut(adj,disabled,touches):
    """Compute and certify a sufficient cut. No minimum-size oracle."""
    alive = ((1<<len(adj))-1) & ~disabled
    cut = sum(1<<v for v in members(alive) if len(touches[v])>1)
    f = nx.Graph()
    f.add_nodes_from(members(alive & ~cut))
    owner = {v:next(iter(touches[v]),None) for v in f}
    roots = nx.utils.UnionFind(f)
    for v in f:
        for u in members(adj[v] & alive):
            if u>=v or cut>>u&1:
                continue
            a,b = roots[v],roots[u]
            if a==b or (owner[a]!=owner[b] and None not in (owner[a],owner[b])):
                # Previously joined trees stay merged in this heuristic.
                # Deleting v can only split them in the final certificate.
                cut |= 1<<v
                break
            roots.union(a,b)
            owner[roots[a]] = owner[b] if owner[a] is None else owner[a]
            f.add_edge(u,v)
    trees = []
    f.remove_nodes_from(tuple(members(cut)))
    for cc in nx.connected_components(f):
        paths = set().union(*(touches[j] for j in cc))
        assert len(paths)<=1 and nx.is_tree(f.subgraph(cc))
        trees.append((next(iter(paths),None),sum(1<<j for j in cc)))
    return cut,trees


def forest_count(adj,mask):
    """Exact independent-set count on the active part of a forest."""
    z = 1
    while mask:
        root = (mask & -mask).bit_length()-1
        mask ^= 1<<root
        stack = [(root,None)]
        scores = {root:(1,1)}
        for v,p in stack:
            live = mask&adj[v]
            mask ^= live
            for j in members(live):
                scores[j] = (1,1)
                stack.append((j,v))
        for v,p in reversed(stack[1:]):
            x,y = scores[v]
            a,b = scores[p]
            scores[p] = a*(x+y),b*x
        z *= sum(scores[root])
    return z


class ExactPaths(PathGeometry):
    """Input is the labelled edge list and marker in the received join."""
    def __init__(self,triples,marker):
        super().__init__(triples,marker)
        self.lengths = [len(s)+1 for _,s,_ in self.paths]
        self.comparisons = tuple(((j,tuple(range(self.lengths[j]))),
                                  (i,tuple(ys[bisect_right(xs,v)]-1
                                           for v in range(self.lengths[i]))))
                                 for (i,j),(xs,ys) in self.steps.items())
        touch = [set() for _ in self.orbits]
        self.blocks = [[0]*n for n in self.lengths]
        for (i,j),k in self.delete.items():
            touch[j].add(i)
            self.blocks[i][k] |= 1<<j
        for table in self.blocks:
            for a in range(1,len(table)):
                table[a] |= table[a-1]
        self.cut,self.trees = orbit_cut(self.adj,self.disabled,touch)
        self.stats['cutset'] = self.cut.bit_count()
        self.rows = tuple(self.sections())
        self.counts = tuple(sum(r.size for r in self.rows if r.bit==b) for b in (0,1))
        if not sum(self.counts):
            raise ArithmeticError("missing default")

    def sections(self):
        full = (1<<len(self.orbits))-1
        for bit,active,on,off,lo,hi in self.rectangles():
            undecided = self.cut & ~(on|off)
            add = undecided
            while True:
                if not any(self.adj[v]&add for v in members(add)):
                    fixed = on|add
                    free = full & ~(on|off|self.cut)
                    for v in members(add):
                        free &= ~self.adj[v]
                    w = [[int(a<=x<=b and not (mask&fixed))
                          for x,mask in enumerate(table)]
                         for a,b,table in zip(lo,hi,self.blocks)]
                    factor = 1
                    for i,tree in self.trees:
                        live = free&tree
                        if not live:
                            continue
                        if i is None:
                            factor *= forest_count(self.adj,live)
                        else:
                            for x,mask in enumerate(self.blocks[i]):
                                w[i][x] *= forest_count(self.adj,live&~mask)
                    size = factor*mass(w,self.comparisons,self.stats)
                    assert size>=0
                    if size:
                        yield Section(bit,active,fixed,free,factor,tuple(map(tuple,w)),size)
                if not add:
                    break
                add = (add-1)&undecided

    def unrank(self,index,*,bit=None):
        """Unrank labelled selections by nonnegative interval masses only."""
        if not isinstance(index,int) or index<0 or bit not in (None,0,1):
            raise ValueError("invalid index or bit")
        for r in self.rows:
            if bit is not None and r.bit!=bit:
                continue
            if index<r.size:
                break
            index -= r.size
        else:
            raise IndexError("selection rank out of range")
        weights = list(r.weights)
        lengths = []
        for i,n in enumerate(self.lengths):
            a,b = 0,n
            while b-a>1:
                mid = (a+b)//2
                t = weights[i]
                weights[i] = t[:mid]+(0,)*(n-mid)
                left = r.scalar*mass(weights,self.comparisons,self.stats)
                assert left>=0
                if index>=left:
                    index -= left
                    weights[i] = (0,)*mid+t[mid:]
                    a = mid
                else:
                    b = mid
            lengths.append(a)
        free = r.free & ~self.blocked(lengths)
        assert 0<=index<forest_count(self.adj,free)
        chosen = r.required
        while free:
            v = free&-free
            free ^= v
            lower = forest_count(self.adj,free)
            if index>=lower:
                index -= lower
                chosen |= v
                free &= ~self.adj[v.bit_length()-1]
        assert index==0
        return self.lift_if_legal(r,lengths,chosen)

    def draw(self,rng,*,bit=None):
        size = sum(self.counts) if bit is None else self.counts[bit]
        if not size:
            raise ValueError("empty sector")
        return self.unrank(rng.randrange(size),bit=bit)

    def named(self,model,rng):
        if self.marker!=model.marker or self.source!=tuple(model.triples):
            raise ValueError("different measured input")
        return model.draw(self.counts,self.draw,rng)
