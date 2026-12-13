"""Signed hub control at unit Dobrushin row sum. No changes to the cubic sampler."""

from collections import defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import lcm

from binary_column_base_packing import set_bits
from exact_draws_by_interval_refinement_on_mixed_prism_ports import thermal
from ferromagnetic_indicator_cuts_on_the_measured_sat_prism import CutWork,choose,verify_frame
from information_bases_on_surviving_measured_prism_shores import InformationShore,preferred
from perfect_matchings_in_received_exact_one_prism_ports import ReceivedMatchingReference,rational_index
from signed_cubic_cuts_of_the_measured_sat_prism import (
    CubicShore,Kernel,SignedCubicReference,align,circuits,connected_after,vertex_pair,
)


def low_high_frame(columns,h):
    """Detect all nonseparating weight-three and weight-five cocircuits."""
    check = [0]*len(columns)
    for j,row in enumerate(circuits(columns)):
        for i in set_bits(row):
            check[i] |= 1<<j
    pairs = defaultdict(list)
    for i,j in combinations(range(len(columns)),2):
        pairs[check[i]^check[j]].append((i,j))
    stars = []
    for a,b,c in combinations(range(len(columns)),3):
        d = check[a]^check[b]^check[c]
        if not d and connected_after(columns,(a,b,c)):
            stars.append((a,b,c))
        for i,j in pairs.get(d,()):
            if c<i and connected_after(columns,(a,b,c,i,j)):
                stars.append((a,b,c,i,j))
    ends = [[] for _ in columns]
    low = []
    for v,row in enumerate(stars):
        if len(row)==3:
            low.append(v)
        for j in row:
            ends[j].append(v)
    if any(sorted(len(stars[v]) for v in e)!=[3,5] for e in ends):
        raise ValueError("expected one low incidence and one high incidence")
    edges = tuple(tuple(e) for e in ends)
    if len(set(edges))!=len(edges):
        raise ValueError("parallel sites")
    basis,inverse = verify_frame(columns,h,edges)
    return tuple(range(len(stars))),tuple(low),edges,basis,inverse


@lru_cache(maxsize=64)
def odds_table(a,b):
    return tuple(tuple(Fraction(5,4)**(2*i-a)*Fraction(3,2)**(j-b)
                       for j in range(2*b+1)) for i in range(a+1))


def rules(single,double):
    """Entries refer to adjusted uses. A real neighbor can appear several times."""
    sites = tuple(sorted({u for u,t in single+double}))
    indices = {v:i for i,v in enumerate(sites)}
    unary = [(indices[v],t) for v,t in single]
    paired = [(indices[v],t) for v,t in double]
    table = odds_table(len(single),len(double)//2)
    probs = []
    for x in range(1<<len(sites)):
        i = sum((x>>k^t)&1 for k,t in unary)
        j = sum((x>>k^t)&1 for k,t in paired)
        p = table[i][j]
        probs.append(Fraction(p.numerator,p.numerator+p.denominator))
    denominator = lcm(*(p.denominator for p in probs))
    nums = tuple(p.numerator*(denominator//p.denominator) for p in probs)
    influence = Fraction(sum(max(abs(v-nums[i^(1<<j)]) for i,v in enumerate(nums))
                             for j in range(len(sites))),denominator)
    if influence>1:
        raise ValueError("supercritical influence")
    return sites,denominator,nums,influence


class Sweep:
    update = Kernel.update

    def __init__(self,vertices,low,factors):
        self.removed = {v:[] for v in low}
        self.left = tuple(v for v in vertices if v not in self.removed)
        singles = {v:[] for v in self.left}
        doubles = {v:[] for v in self.left}
        load = dict.fromkeys(self.left,0)
        for u,v,t in factors:
            if u not in self.removed:
                u,v = v,u
            if u not in self.removed or v not in load:
                raise ValueError("expected a bipartite prefix")
            self.removed[u].append((v,t))
            load[v] += 1
        if max(load.values(),default=0)>5:
            raise ValueError("high degree exceeds five")
        for row in self.removed.values():
            if len(row)>3 or len({u for u,t in row})!=len(row):
                raise ValueError("low degree or simplicity")
            for v,t in row:
                uses = singles[v] if len(row)==2 else doubles[v]
                uses.extend((u,b^t) for u,b in row if u!=v)
        self.rules = {v:rules(singles[v],doubles[v]) for v in self.left}

    def draw(self,rng,work):
        work.draws += 1
        values,history = {},[]
        while len(values)<len(self.left):
            for _ in range(max(1,len(history))):
                order = list(self.left)
                rng.shuffle(order)
                history.append([(v,rng.randrange(self.rules[v][1])) for v in order])
            values = {}
            for sweep in reversed(history):
                for v,coin in sweep:
                    self.update(values,v,coin)
                    work.steps += 1
        for v,row in self.removed.items():
            a,b = vertex_pair(row,values)
            values[v] = int(rng.randrange(a+b)>=a)
        return values


@lru_cache(maxsize=64)
def sweep(vertices,low,factors):
    return Sweep(vertices,low,factors)


class SweepShore(CubicShore):
    def __init__(self,law,old,logical):
        InformationShore.__init__(self,law,old,logical)
        if any(w!=1 for _,_,w in self.costs):
            raise ValueError("expected unit net preferences")
        self.vertices,self.low,self.edges,self.forest,self.inverse = low_high_frame(
            [m for m,b,w in self.costs],self.h)
        self.factors = tuple((u,v,b) for (u,v),(_,b,_) in zip(self.edges,self.costs,strict=True))
        self.constant = self.scale<<self.h

    def scaled(self,j,rng,work):
        work.scaled += 1
        if rng.randrange(4)==0:
            return False
        colors = sweep(self.vertices,self.low,self.factors[:j]).draw(rng,work)
        u,v,b = self.factors[j]
        return colors[u]^colors[v]!=b

    def draw_exact(self,rng,work):
        colors = sweep(self.vertices,self.low,self.factors).draw(rng,work)
        return self.lift(self.coordinate(colors),rng)


def signed_ground(ss,agreement,rng,work):
    if agreement is None:
        return choose(ss,rng,work).draw_exact(rng,work)
    order,omit,inverse,shift = agreement
    base = ss[0]
    prefix = tuple(edge for j,edge in enumerate(base.factors) if j!=omit)
    while True:
        work.shared += 1
        i = rational_index([s.scale for s in ss],rng)
        x = sweep(base.vertices,base.low,prefix).draw(rng,work)
        if omit is not None:
            u,v,b = base.factors[omit]
            if x[u]^x[v]^b^i and rng.randrange(2):
                continue
        if not i:
            return base.lift(base.coordinate(x),rng)
        word = preferred(inverse,(x[base.edges[j][0]]^x[base.edges[j][1]]
                                  for j in base.forest))^shift
        return ss[i].lift(word,rng)


class SignedSweepReference(SignedCubicReference):
    shore_type = SweepShore

    def __init__(self,reader,pins,observations,*,weight=None):
        self.native = reader.native
        self.observations = tuple(observations)
        ReceivedMatchingReference.__init__(self,reader,pins,self.observations,weight=weight)
        self.core = align(self.shores)

    def logical_draw(self,rng,*,work=None):
        work = CutWork() if work is None else work
        def feasible(x):
            return all((x&row).bit_count()%2==b for _,row,b in self.fiber.logical)
        return thermal(self.law.N,self.law.q,self.law.floor,feasible,self.law.energy,
                       lambda:signed_ground(self.shores,self.core,rng,work),rng,work)
