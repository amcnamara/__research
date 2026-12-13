"""Positive envelopes for suffix lengths in measured Latin triangles.

The default residual backend uses the degree-five ordered tree with tolerance
epsilon. Passing epsilon=None selects an exact exponential independent-set
counter for small controls. A draw rejection always restarts the whole race.
"""
from bisect import bisect_right
from collections import Counter, defaultdict
from dataclasses import dataclass
from fractions import Fraction
from functools import cache
from itertools import product
from math import lcm, prod

import networkx as nx

from permuted_singletons_on_cycles_of_paired_prism_contacts import ReceivedCycles
from reading_independent_set_laws_from_numbered_prism_measurements import UnitHardCore


def boxes(lo,hi,scale):
    """Subdivide the translated range. Scale one is dyadic."""
    a = lo
    while a<=hi:
        b = min(hi,a+(a-lo)//scale)
        yield a,b
        a = b+1


def members(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length()-1
        mask ^= bit


class Residual:
    """Estimate Z and draw a set on any induced graph of the closed orbits."""
    def __init__(self,adj,epsilon):
        self.adj = adj
        self.full = (1<<len(adj))-1
        self.epsilon = epsilon
        self.tree = None
        if epsilon is not None:
            if not 0<epsilon<1:
                raise ValueError("need 0 < epsilon < 1")
            self.delta = Fraction(epsilon)/(256*max(1,len(adj)))
            g = nx.Graph()
            g.add_nodes_from(range(len(adj)))
            g.add_edges_from((i,j) for i,a in enumerate(adj) for j in members(a))
            self.tree = UnitHardCore(g,[1]*len(adj))

        @cache
        def count(mask):
            if not mask:
                return 1
            i = mask & -mask
            rest = mask ^ i
            return count(rest)+count(rest & ~adj[i.bit_length()-1])

        @cache
        def partition(mask):
            if self.tree is None:
                return count(mask)
            z = Fraction(1)
            while mask:
                i = mask & -mask
                z /= 1-self.chance(mask,i)
                mask ^= i
            return z

        self.partition = partition

    def chance(self,mask,i):
        u = i.bit_length()-1
        if self.tree is None:
            return Fraction(self.partition((mask^i)&~self.adj[u]),self.partition(mask))
        a,b = self.tree.probability(mask,u,self.delta)
        return (a+b)/2

    def draw(self,mask,rng):
        chosen = 0
        while mask:
            i = mask & -mask
            p = self.chance(mask,i)
            mask ^= i
            if rng.randrange(p.denominator)<p.numerator:
                chosen |= i
                mask &= ~self.adj[i.bit_length()-1]
        return chosen


@dataclass(frozen=True)
class Box:
    bit: int
    active: frozenset
    required: int
    free: int
    ranges: tuple
    mass: object


class Lottery:
    def __init__(self,rows):
        self.rows = rows
        q = lcm(*(r.mass.denominator for r in rows))
        acc = 0
        self.ends = []
        for r in rows:
            acc += r.mass.numerator*(q//r.mass.denominator)
            self.ends.append(acc)
        self.mass = Fraction(acc,q)

    def choose(self,rng):
        if not self.rows:
            raise ValueError("empty sector")
        return self.rows[bisect_right(self.ends,rng.randrange(self.ends[-1]))]


class PathGeometry:
    """Common path decomposition and disjoint marker rectangles."""
    def __init__(self,triples,marker):
        self.marker = marker
        self.source = tuple(triples)
        self.data = ReceivedCycles(self.source,marker)
        self.stats = Counter()
        self._recover()

    def _recover(self):
        g = self.data
        graph = nx.Graph(list(g.require.values()))
        fixed = self.fixed = set()
        breaks = self.breaks = []
        for comp in nx.connected_components(graph):
            if len(comp)!=3 or graph.subgraph(comp).size()!=3:
                raise ValueError("expected triangles")
            local = [v for v in comp if set(g.require[v])<=comp]
            if len(local)>1:
                raise ValueError("expected zero or one self-opposite per triangle")
            if local:
                fixed.add(local[0])
            else:
                breaks.append(tuple(sorted(comp)))
        boundary = self.boundary = {v for comp in breaks for v in comp}
        moving = set(g.require)-boundary-fixed
        succ = {}
        for u,(a,b) in g.require.items():
            if u in fixed or a in boundary:
                continue
            succ[u], = {a,b}-fixed
        assert set(succ.values())==moving and len(succ)==len(moving)
        self.paths = []
        self.loc = {}
        self.direct = {}
        for u in sorted(boundary):
            v = u
            seq = []
            while v in succ:
                v = succ[v]
                seq.append(v)
            if seq:
                for j,x in enumerate(seq):
                    self.loc[x] = len(self.paths),len(seq)-j
                self.paths.append((u,tuple(seq),g.require[v]))
            else:
                self.direct[u] = g.require[u]
        self.orbits = []
        owner = self.owner = {}
        for u in sorted(moving-set(self.loc)):
            if u in owner:
                continue
            v,row = u,[]
            while v not in owner:
                owner[v] = len(self.orbits)
                row.append(v)
                v = succ[v]
            assert v==u
            self.orbits.append(tuple(row))
        self.dimension = len(self.paths)
        self.adj = [0]*len(self.orbits)
        self.disabled = 0
        down = defaultdict(list)
        self.delete = {}
        for j in fixed:
            x,y = g.require[j]
            if x in owner and y in owner:
                i,k = owner[x],owner[y]
                if i==k:
                    self.disabled |= 1<<i
                else:
                    self.adj[i] |= 1<<k
                    self.adj[k] |= 1<<i
            elif x in self.loc and y in self.loc:
                (i,a),(k,b) = sorted((self.loc[x],self.loc[y]))
                down[i,k].append((a,b))
            else:
                if x in owner:
                    x,y = y,x
                i,a = self.loc[x]
                edge = i,owner[y]
                self.delete[edge] = min(self.delete.get(edge,a),a)
        # Replace each bundle of parallel path conflicts by a staircase.
        self.steps = {}
        for edge,constraints in down.items():
            xx,yy = [],[1+len(self.data.tied)]
            for a,b in sorted(constraints):
                if b<yy[-1]:
                    xx.append(a)
                    yy.append(b)
            self.steps[edge] = xx,yy
        for j in range(len(self.adj)):
            self.adj[j] &= ~self.disabled
            if self.disabled>>j&1:
                self.adj[j] = 0

    def blocked(self,suffix):
        for (i,j),(x,y) in self.steps.items():
            if suffix[j]>=y[bisect_right(x,suffix[i])]:
                return None
        return sum(1<<v for v in {k for (i,k),a in self.delete.items() if suffix[i]>=a})

    def rectangles(self):
        # Pin the source and both targets at the probe, including the silent mode.
        g = self.data
        u,kind = g.mark
        v,w = g.require[u]
        query = ((0,0,0),(0,1,0),(0,0,1),(1,1,0),(1,0,1))
        for setting in product(*[(None,)+r for r in self.breaks]):
            active = frozenset(j for j in setting if j is not None)
            if any(i in active and active.isdisjoint(row) for i,row in self.direct.items()):
                continue
            for x,y,z in query:
                bit = int((2 if x else 0 if y+z else 1)==kind)
                lo = [len(s) if i in active else 0 for i,s,_ in self.paths]
                hi = [0 if active.isdisjoint(row) else len(s) for _,s,row in self.paths]
                on,off = 0,self.disabled
                for j,b in ((u,x),(v,y),(w,z)):
                    if j in self.boundary or j in self.fixed:
                        if (j in active)!=b:
                            break
                    elif j in self.loc:
                        k,h = self.loc[j]
                        if b:
                            lo[k] = max(lo[k],h)
                        else:
                            hi[k] = min(hi[k],h-1)
                    else:
                        m = 1<<self.owner[j]
                        if b:
                            on |= m
                            off |= self.adj[self.owner[j]]
                        else:
                            off |= m
                else:
                    if on&off or any(a>b for a,b in zip(lo,hi)):
                        continue
                    self.stats["rectangles"] += 1
                    self.stats["tuples"] += prod(b-a+1 for a,b in zip(lo,hi))
                    yield bit,active,on,off,lo,hi

    def lift_if_legal(self,row,lengths,chosen):
        deleted = self.blocked(lengths)
        if deleted is None or deleted&chosen:
            return None
        flags = set(row.active)
        for i in members(chosen):
            flags.update(self.orbits[i])
        for (_,s,_),n in zip(self.paths,lengths,strict=True):
            flags.update(s[len(s)-n:])
        result = self.data.selected(flags)
        assert (self.marker in result)==row.bit
        return result


class PathSampler(PathGeometry):
    """Only the unordered triples and the marked labelled edge are supplied."""
    def __init__(self,triples,marker,*,epsilon=Fraction(1,100),scale=1,limit=1000000):
        super().__init__(triples,marker)
        if not isinstance(scale,int) or scale<1:
            raise ValueError("need a positive integer scale")
        self.scale = scale
        self.limit = limit
        self.residual = Residual(self.adj,epsilon)
        rows = list(self._prepare())
        if not rows:
            raise ArithmeticError("lost the default")
        self.both = Lottery(rows)
        self.sectors = tuple(Lottery([r for r in rows if r.bit==b]) for b in (0,1))

    def _prepare(self):
        for bit,active,on,off,lo,hi in self.rectangles():
            for row in product(*(boxes(a,b,self.scale) for a,b in zip(lo,hi))):
                self.stats["inspected"] += 1
                if self.limit is not None and self.stats["inspected"]>self.limit:
                    raise ArithmeticError("envelope budget exceeded")
                deleted = self.blocked([a for a,b in row])
                if deleted is None or deleted&on:
                    continue
                free = self.residual.full & ~(on|off|deleted)
                z0 = self.residual.partition(free)
                self.stats["positive"] += 1
                yield Box(bit,active,on,free,row,z0*prod(b-a+1 for a,b in row))

    def attempt(self,rng,bit=None):
        row = (self.both if bit is None else self.sectors[bit]).choose(rng)
        lengths = tuple(rng.randrange(a,b+1) for a,b in row.ranges)
        chosen = row.required|self.residual.draw(row.free,rng)
        self.stats["proposed"] += 1
        answer = self.lift_if_legal(row,lengths,chosen)
        if answer is None:
            self.stats["rejected"] += 1
        return answer

    def draw(self,rng,*,bit=None):
        while True:
            answer = self.attempt(rng,bit)
            if answer is not None:
                return answer

    def named(self,model,rng):
        """Thermal race with the whole ground proposal, never just the accepted count."""
        if self.marker!=model.marker or self.source!=tuple(model.triples):
            raise ValueError("different measured input")
        q = model.law.q
        floor = self.both.mass*model.unit
        chance = floor/(floor+model.fiber.logical_count*q)
        while True:
            if rng.randrange(chance.denominator)<chance.numerator:
                hit = self.attempt(rng)
                if hit is not None:
                    return model.lift(hit,rng)
                continue
            self.stats["tail"] += 1
            w = model.fiber.uniform_logical(rng)
            gap = model.law.energy(w)-model.law.floor
            if gap<0:
                raise ArithmeticError("below floor")
            if gap and rng.randrange(q.denominator**(gap-1))<q.numerator**(gap-1):
                return model.fiber.lift(w,rng)
