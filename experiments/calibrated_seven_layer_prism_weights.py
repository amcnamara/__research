"""Read an attached fan and path from two recovered unit graphs. Price the physical XOR."""

from dataclasses import dataclass
from fractions import Fraction as F
from functools import lru_cache
from math import ceil, floor

import networkx as nx

from joining_cyclic_planar_sat_piece_interfaces import NumberedCyclicSAT
from named_parities_on_observed_planar_sat_fibers import NamedParityFiber
from parity_of_correlated_occupations_on_a_numbered_prism import ParityReference


class SoftOdds:
    """Ordered deletion at activity 3/4, with outward dyadic arithmetic and a hard depth limit."""
    def __init__(self, graph):
        if (graph.is_directed() or graph.is_multigraph() or nx.number_of_selfloops(graph)
                or any(d > 6 for _, d in graph.degree)):
            raise ValueError("simple degree-six graph required")
        index = {u:i for i,u in enumerate(graph)}
        self.adj = [sum(1<<index[v] for v in graph[u]) for u in graph]
        self.full = (1<<len(graph))-1
        self.calls = self.depth = 0

    def ratio(self, mask, v):
        if not ((mask>>v)&1):
            raise ValueError("deleted vertex")
        # A stack avoids using the host recursion limit in the complexity bound.
        depth = 1
        stop = min(mask.bit_count(),4096)
        while True:
            self.depth = max(self.depth,depth)
            scale = 1 << (4*depth+24)
            todo = [(mask,v,depth)]
            memo = {}
            while todo:
                item = todo.pop()
                if item in memo:
                    continue
                active,u,left = item
                children = self.adj[u]&active
                if not children:
                    memo[item] = 3*scale//4, 3*scale//4
                    continue
                if left == 0:
                    memo[item] = 0,3*scale//4
                    continue
                rest = active ^ (1<<u)
                visits = []
                while children:
                    bit = children & -children
                    visits.append((rest,bit.bit_length()-1,left-1))
                    rest ^= bit
                    children ^= bit
                missing = [key for key in visits if key not in memo]
                if missing:
                    todo.append(item)
                    todo.extend(missing)
                    continue
                num = 3*scale//4
                small = large = 1
                for key in visits:
                    lo,hi = memo[key]
                    num *= scale
                    small *= scale+lo
                    large *= scale+hi
                memo[item] = num//large, -(-num//small)
            self.calls += len(memo)
            lo,hi = memo[mask,v,depth]
            if 2000*(hi-lo) <= scale:
                return F(lo,scale),F(hi,scale)
            if depth == stop:
                raise ArithmeticError("the soft interval did not contract")
            depth = min(stop,2*depth)

    def count(self):
        """Bound Z(1) via the full-graph derivative and the sequential Z(3/4)."""
        low = high = F(1)
        occ_low = occ_high = F(0)
        active = self.full
        for i in range(len(self.adj)):
            a,b = self.ratio(self.full,i)
            occ_low += a/(1+a)
            occ_high += b/(1+b)
            if active != self.full:
                a,b = self.ratio(active,i)
            low *= 1+a
            high *= 1+b
            active ^= 1<<i
        return (low*F(4,3)**floor(occ_low),
                high*F(4,3)**ceil(occ_high)*F(209,200)**len(self.adj))


@lru_cache(maxsize=8)
def branch(degree, height, blocked):
    """One attached leaf free/vacant. Return total and XOR-one counts."""
    a = b = c = 1
    d = int(not blocked)
    for _ in range(height):
        c,d = (c+d)*(a+b)**(degree-1),c*a**(degree-1)
        a,b = (a+b)**degree,a**degree
    return a*c+a*d+b*c,a*d+b*c


def find_contact(g, marks, degree, height):
    """Identify all layers, requiring a single bridge beyond the last layer if nonempty."""
    if not (1 <= degree <= 5 and height >= 1 and len(marks)==2
            and g.has_edge(*sorted(marks)) and nx.is_connected(g)):
        raise ValueError("connected marked edge and valid fan needed")
    dist = nx.multi_source_dijkstra_path_length(g,set(marks),cutoff=height,weight=None)
    contact = []
    for v,h in dist.items():
        if h==0:
            if len(g[v]) != degree+1:
                raise ValueError("wrong root degree")
            continue
        if sum(dist.get(w)==h-1 for w in g[v]) != 1 or any(dist.get(w)==h for w in g[v]):
            raise ValueError("interior collision")
        if h < height:
            if len(g[v]) != degree+1:
                raise ValueError("wrong interior degree")
        else:
            contact.extend(w for w in g[v] if w not in dist)
    if len(contact)>1:
        raise ValueError("more than one outgoing edge")
    return g.subgraph(set(g)-dist.keys()).copy(), next(iter(contact),None)


@dataclass(frozen=True)
class Sector:
    low: F
    high: F
    p: F
    q: F


def front_estimate(degree, height, bounds):
    V,vo = branch(degree,height,False)
    W,wo = branch(degree,height,True)
    rates = [F(vo,V),F(wo,W)]
    return Sector(W*bounds[0],V*bounds[1],min(rates),max(rates))


def calibration_estimate(degree, height, j):
    """Fibonacci continuation with no linear scan in the index."""
    if j<0:
        raise ValueError("negative path")
    a,b = 0,1
    for c in bin(j)[2:]:
        u,v = a*(2*b-a),a*a+b*b
        a,b = (u,v) if c=='0' else (v,u+v)
    V,vo = branch(degree,height,False)
    W,wo = branch(degree,height,True)
    total = b*V+a*W
    p = F(b*vo+a*wo,total)
    return Sector(total,total,p,p)


def robust_index(decisions):
    """Recover the last high index from the count, including adversarial scattered errors."""
    if not decisions or any(bit not in (0,1) for bit in decisions):
        raise ValueError("one binary decision for every length required")
    return max(0,sum(decisions)-1)


def mixture(front, back, scalar_front=1, scalar_back=1):
    """An interval common to the normalized ground laws given these count bounds."""
    low,high = F(scalar_front)*front.low,F(scalar_front)*front.high
    back_weight = F(scalar_back)*back.low
    if not (0 < low <= high and back_weight > 0 and back.low == back.high and back.p == back.q):
        raise ValueError("positive front bounds and an exact calibration required")
    def value(a,p):
        return (a*p+back_weight*back.p)/(a+back_weight)
    return (min(value(low,front.p),value(high,front.p)),
            max(value(low,front.q),value(high,front.q)))


def coin(interval, tail, rng):
    lo,hi = interval
    if not (0<=lo<=hi<=1 and 0<=tail<=F(1,4000)):
        raise ValueError("check the rates and thermal envelope")
    if hi-lo > F(499,1000):
        return None
    p = (lo+hi)/2
    a = rng.getrandbits(1)
    return a,a^int(rng.getrandbits(16)<(p.numerator<<16)//p.denominator)


def classify(shores, degree=5, height=8):
    """Receive (simple graph, primary edge, scalar) on each shore. No front designation."""
    matches = []
    for i in (0,1):
        g,m,a = shores[i]
        h,t,b = shores[1-i]
        try:
            outside,_ = find_contact(g,m,degree,height)
            path,u = find_contact(h,t,degree,height-1)
        except ValueError:
            continue
        if path and (not nx.is_tree(path) or len(path[u])>1 or any(d>2 for _,d in path.degree)):
            continue
        matches.append((outside,len(path),a,b))
    if len(matches)!=1:
        raise ValueError("need an unambiguous fan and path")
    return matches[0]


def interval_from_graphs(shores, degree=5, height=8):
    outside,j,a,b = classify(shores,degree,height)
    calculation = SoftOdds(outside)
    front = front_estimate(degree,height,calculation.count())
    back = calibration_estimate(degree,height-1,j)
    return mixture(front,back,a,b), (len(outside),j,a,b,calculation.calls,calculation.depth)


def interval_from_names(model, pins, pair, degree=5, height=8):
    if (len(model.shores)!=2 or len(pair)!=2 or len(set(pair))!=2
            or not set(pair).isdisjoint(pins) or
            any(not set(pair).isdisjoint(p) for p,b in model.observed)):
        raise ValueError("expected two occupied shores and two untouched names")
    first = NamedParityFiber(model.native,model.ref,model.observed+(((pair[0],),0),))
    if first.logical!=model.fiber.logical or 2*first.lift_count!=model.fiber.lift_count:
        raise ValueError("the first name must be fair at fixed logical word")
    shores = []
    for sh,(marks,c,_) in zip(model.shores,model.inspect(pair,price=False),strict=True):
        if c or not marks:
            raise ValueError("need two primary occupations and zero offset")
        shores.append((sh.graph,marks,sh.constant))
    return interval_from_graphs(shores, degree, height)


def calibrated_pair(printed,pins,observations,pair,rng,*,weight=None,degree=5,height=8):
    model = ParityReference(NumberedCyclicSAT(printed),pins,observations,weight=weight)
    interval,stats = interval_from_names(model,pins,pair,degree,height)
    sample = coin(interval,model.fiber.logical_count*model.law.q,rng)
    return sample,interval,stats
