"""Invert the actual second split. Read a guarded pair by feasibility or first replacement."""

from collections import Counter
from fractions import Fraction
from itertools import product

import networkx as nx

from linear_positive_triples_on_a_programmable_prism import Program
from perfect_matchings_in_received_exact_one_prism_ports import rational_index
from two_route_marker_odds_without_counting_prism_completions import PairCoin


class InnerSplit:
    """Read just the numbered labelled triples, zero-based marker and its polarity."""

    def __init__(self,triples,marker,inverted):
        n = len(triples)
        if n==0 or n%9 or not 0<=marker<n or inverted not in (0,1):
            raise ValueError("wrong service size or tap")
        m = n//3
        self.edges = {}
        successor = [None]*m
        for j,(a,b,c) in enumerate(triples):
            if min(a,b,c)<0 or max(a,b,c)>=m or a//3!=b//3 or (a,b) in self.edges:
                raise ValueError("expected one edge at each local endpoint pair")
            self.edges[a,b] = j
            if a%3==0:
                if successor[c] is not None:
                    raise ValueError("missing a unique exported tag")
                successor[c] = b
            elif c!=b//3*3+(b+a%3)%3:
                raise ValueError("inconsistent internal tag")
        self.inner = Program(tuple(successor),bool(inverted))
        if self.edges[0,1-inverted]!=marker:
            raise ValueError("wrong tapped position")
        self.inverted = int(inverted)
        cycles = self.inner.cycles()
        labels = {s:k for k,cycle in enumerate(cycles,1) for s in cycle}
        self.cycles = cycles
        self.rows = tuple(tuple(labels[3*r+j] for j in range(3)) for r in range(n//9))
        self.mark = labels[1-inverted]
        self.names = frozenset(labels.values())
        self.default = frozenset(r[0] for r in self.rows)
        self.triples = tuple(map(tuple,triples))
        self.marker = marker

    def lift(self,true):
        """Return the labelled edge set, including all three distinct tags per row."""
        picked = []
        for i,row in enumerate(self.rows):
            k, = [j for j,v in enumerate(row) if v in true]
            picked.extend(self.edges[3*i+t,3*i+(k+t)%3] for t in range(3))
        return tuple(sorted(picked))

    def propagate(self,bit):
        return propagate(self.rows,{self.mark:self.inverted^bit})


def propagate(rows,known):
    """Preserve repeated occurrences within a row. Collapse duplicate equations."""
    known = dict(known)
    rows = set(tuple(sorted(r)) for r in rows)
    while True:
        left = set()
        size = len(known)
        for row in sorted(rows):
            need = 1-sum(known.get(x,0) for x in row)
            live = tuple(x for x in row if x not in known)
            if need<0 or need>len(live):
                return None
            if need==0:
                known.update(dict.fromkeys(live,0))
            elif len(live)==1:
                known[live[0]]=1
            else:
                for x in live:
                    if live.count(x)>1:
                        known[x]=0
                left.add(live)
        if len(known)==size:
            return known,tuple(sorted(left))
        rows = left


def visit(free,pairs):
    """Generate distinct Boolean solutions of a 2-CNF with polynomial delay."""
    graph = nx.DiGraph()
    for a,b in pairs:
        graph.add_edge(-a,b)
        graph.add_edge(-b,a)
    for part in nx.strongly_connected_components(graph):
        if any(-v in part for v in part):
            return
    order = tuple(sorted(free))
    stack = [set()]
    while stack:
        seen = stack.pop()
        i = next((x for x in order if x not in seen and -x not in seen),None)
        if i is None:
            yield {x for x in seen if x>0}
            continue
        for x in (i,-i):
            new = seen|{x}
            if x in graph:
                new.update(nx.descendants(graph,x))
            if all(-v not in new for v in new):
                stack.append(new)


class Delay:
    """Cover every remaining nonprivate ternary equation by a small set of pins."""

    def __init__(self,variables,residual,limit):
        self.void = residual is None
        self.branch = []
        self.cost = 0
        if self.void:
            return
        pins,rows = residual
        counts = Counter(v for row in rows for v in row)
        self.slack = {}
        self.rows = []
        for row in rows:
            private = next((x for x in row if counts[x]==1),None)
            if len(row)==3 and private is not None:
                self.slack[private] = tuple(x for x in row if x!=private)
            else:
                self.rows.append(row)
        work = [row for row in self.rows if len(row)==3]
        self.cost = len(work)
        while work:
            freq = Counter(v for row in work for v in row)
            p = min(freq,key=lambda v:(-freq[v],v))
            self.branch.append(p)
            if len(self.branch)>limit:
                raise ValueError("uncovered ternary pin budget exceeded")
            work = [row for row in work if p not in row]
        self.base = {x for x,b in pins.items() if b}
        self.free = set(variables)-set(pins)-set(self.branch)-set(self.slack)

    def _part(self,values):
        pins = dict(zip(self.branch,values,strict=True))
        constraints = []
        for pair in self.slack.values():
            if any(pins.get(x)==0 for x in pair):
                continue
            rem = tuple(-x for x in pair if x not in pins)
            if not rem:
                return
            constraints.append(rem if len(rem)==2 else rem*2)
        for row in self.rows:
            live = tuple(v for v in row if v not in pins)
            need = 1-sum(pins.get(v,0) for v in row)
            if need<0 or need>len(live):
                return
            if need==0:
                constraints.extend((-v,-v) for v in live)
            elif len(live)==1:
                constraints.append(live*2)
            else:
                a,b = live
                constraints.extend(((a,b),(-a,-b)))
        fixed = self.base|{x for x,b in pins.items() if b}
        for ones in visit(self.free,constraints):
            ones |= fixed
            ones.update(p for p,(a,b) in self.slack.items() if a not in ones and b not in ones)
            yield ones

    def words(self):
        if not self.void:
            for values in product((0,1),repeat=len(self.branch)):
                yield from self._part(values)


def replaced(words,rng):
    """Stop reservoir sampling at the first alternative to a single default."""
    for j,_ in enumerate(words,1):
        if not rng.randrange(j+1):
            return 1
    return 0


def exact_pair(floor_coin,rec,rng):
    """The argument floor_coin(rng) charges one default and all alternatives."""
    q = rec.law.q
    weights = rec.unit,rec.fiber.logical_count*q
    if not 0<weights[1]<weights[0]:
        raise ValueError("requires a positive cold reference")
    while True:
        if rational_index(weights,rng)==0:
            z = floor_coin(rng)
            break
        if floor_coin(rng):
            continue
        w = rec.fiber.uniform_logical(rng)
        gap = rec.law.energy(w)-rec.law.floor
        if gap<0:
            raise ArithmeticError("negative thermal gap")
        if gap and rng.randrange(q.denominator**(gap-1)) < q.numerator**(gap-1):
            site,sign = rec.fiber.probe
            z = ((w>>site)&1)^sign
            break
    a = rng.getrandbits(1)
    return a,a^z


class GuardedPair:
    """Acquire both splits on one ReceivedJoin and sample only the two names."""

    def __init__(self,rec,*,limit=None):
        self.rec = rec
        g = self.g = InnerSplit(rec.triples,rec.marker,rec.inverted)
        cold = g.propagate(0)
        if cold is None or cold[1] or set(cold[0])!=g.names:
            raise ValueError("default not certified unique")
        if {x for x,b in cold[0].items() if b}!=g.default:
            raise ValueError("bad zero sector")
        if limit is None:
            limit = len(rec.triples).bit_length()
        self.other = Delay(g.names,g.propagate(1),limit)

    def selected(self):
        for word in self.other.words():
            yield self.g.lift(word)

    def floor_coin(self,rng):
        return replaced(self.other.words(),rng)

    def draw(self,rng):
        return exact_pair(self.floor_coin,self.rec,rng)

    def short_coin(self):
        """A fixed dyadic budget at strict joint TV 1/4, including unpadded YES."""
        n = len(self.g.names)
        if not 0<self.rec.law.q<Fraction(1,1<<(self.rec.law.N+n+2)):
            raise ValueError("the registered short-coin tail is required")
        if next(self.other.words(),None) is None:
            return PairCoin(0,0,Fraction(1,1<<(n+2)))
        return PairCoin(3*(1<<(n-1))-1,n+1,Fraction(1,4)-Fraction(1,1<<(n+2)))
