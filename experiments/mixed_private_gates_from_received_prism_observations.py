"""Read and sample hidden mixed gate pairs in the measured numbered prism.

The receiver has the same input as ReceivedMatchingReference. A certificate consists
of small exact elimination records and a polarity for each surviving activity.
"""

from collections import defaultdict
from fractions import Fraction
from itertools import product
from math import prod

from joining_cyclic_planar_sat_piece_interfaces import NumberedCyclicSAT
from joining_planar_sat_ground_counts_at_received_cuts import draw_index
from exact_draws_by_interval_refinement_on_mixed_prism_ports import ExactPairs, Work, interval, thermal
from mixed_signed_prism_block_ratios import condition
from perfect_matchings_in_received_exact_one_prism_ports import (
    EmptyShore, ReceivedMatchingReference, port_tables, remove_forced,
)


def eliminate_private(roots,tables,*,eligible=None):
    """Eliminate a variable exactly whenever its remaining neighbors fit in two bits."""
    factors = [(t.roots,{x:len(w) for x,w in t.words.items()}) for t in tables]
    active = set(roots)
    records = []
    while True:
        neighbors = {v:set() for v in active}
        for scope,_ in factors:
            for v in scope:
                neighbors[v].update(scope)
        candidates = [v for v in active if len(neighbors[v]-{v})<=2
                      and (eligible is None or v in eligible)]
        if not candidates:
            return sorted(active),factors,records
        v = min(candidates)
        boundary = tuple(sorted(neighbors[v]-{v}))
        touched = [(scope,table) for scope,table in factors if v in scope]
        factors = [(scope,table) for scope,table in factors if v not in scope]
        weights = {}
        for key in product((0,1),repeat=len(boundary)):
            row = dict(zip(boundary,key,strict=True))
            choices = []
            for bit in (0,1):
                row[v] = bit
                choices.append(prod(t.get(tuple(row[u] for u in scope),0) for scope,t in touched))
            if any(choices):
                weights[key] = tuple(choices)
        if not weights:
            raise EmptyShore("private elimination has no feasible boundary")
        records.append((v,boundary,weights))
        factors.append((boundary,{k:sum(c) for k,c in weights.items()}))
        active.remove(v)


def group_core(roots,factors):
    """Combine parallel pairs in one order before choosing any vertex signs."""
    scalar = 1
    unary = {v:[1,1] for v in roots}
    binary = defaultdict(lambda:[1,1,1,1])
    for scope,values in factors:
        if not scope:
            scalar *= values.get((),0)
        elif len(scope)==1:
            for i in (0,1):
                unary[scope[0]][i] *= values.get((i,),0)
        elif len(scope)==2:
            u,v = sorted(scope)
            for i,pair in enumerate(product((0,1),repeat=2)):
                key = pair if scope[0]==u else pair[::-1]
                binary[u,v][i] *= values.get(key,0)
        else:
            raise ValueError("surviving row has more than two active neighbors")
    if not scalar or any(not any(w) for w in unary.values()):
        raise EmptyShore("a constant or unary factor vanishes")
    return scalar,unary,binary


def orient_core(roots,factors,kernel_type=ExactPairs):
    """Infer one common heavy corner per endpoint from all its combined pair tables."""
    scalar,unary,binary = group_core(roots,factors)
    frame = {}
    edges = []
    for (u,v),table in sorted(binary.items()):
        if not any(table):
            raise EmptyShore("a full pair table vanishes")
        m = table.index(max(table))
        if table.count(table[m])!=1:
            raise ValueError("no unique largest pair entry")
        for site,flip in ((u,m//2),(v,m%2)):
            if frame.setdefault(site,flip)!=flip:
                raise ValueError("inconsistent heavy corners on one named site")
        edges.append((u,v,tuple(table[i^m] for i in range(4))))
    for v,w in unary.items():
        if frame.setdefault(v,int(w[1]>w[0])):
            w.reverse()
    kernel = kernel_type(unary,edges)
    if not kernel.scale:
        raise EmptyShore("no residual filling")
    return scalar,frame,kernel


class PrivateGateShore:
    def __init__(self,law,old,logical,*,kernel_type=ExactPairs):
        self.old,self.n = old,law.n
        size,raw = port_tables(law,old,logical)
        self.fixed,self.tables = remove_forced(raw)
        roots,factors,self.trace = eliminate_private(set(range(size))-self.fixed.keys(),self.tables)
        self.scalar,self.frame,self.kernel = orient_core(roots,factors,kernel_type)

    def mass(self,tolerance):
        return self.scalar*self.kernel.partition(tolerance)

    def mass_interval(self,level,work):
        """Enclose the complete shore total by telescoping at the all-vacant word."""
        active = self.kernel.active.copy()
        low = high = self.scalar*self.kernel.scale
        for v in self.kernel.active:
            a,b = interval(v,active,self.kernel.neighbors,level,work)
            low *= 1+a
            high *= 1+b
            condition(v,0,active,self.kernel.pairs)
        return low,high

    def restore(self,oriented,rng):
        values = {v:x^self.frame[v] for v,x in oriented.items()}
        for v,scope,choices in reversed(self.trace):
            key = tuple(values[u] for u in scope)
            values[v] = draw_index(choices[key],rng)
        word = self.old
        for i,table in enumerate(self.tables):
            key = tuple(values[v] for v in table.roots)
            word |= rng.choice(table.words[key]) << (self.n+12*i)
        return word

    def draw(self,tolerance,rng):
        return self.restore(self.kernel.draw(rng,tolerance),rng)

    def draw_exact(self,rng,work):
        return self.restore(self.kernel.draw_exact(rng,work),rng)


def exact_shore(shores,rng,work):
    """Choose in proportion to the two unknown totals with a single refining tape."""
    if len(shores)==1:
        return shores[0]
    first,second = shores
    prefix = used = level = 0
    while True:
        a,b = first.mass_interval(level,work)
        c,d = second.mass_interval(level,work)
        places = 2*level+12
        prefix = (prefix << (places-used)) | rng.getrandbits(places-used)
        work.coins += places-used
        used = places
        work.levels = max(work.levels,level)
        if (prefix+1)*(a+d) <= (1<<places)*a:
            return first
        if prefix*(b+c) >= (1<<places)*b:
            return second
        work.refinements += 1
        level += 1


class ReceivedPrivateGates(ReceivedMatchingReference):
    """Use positive-ground proposals at the registered cold weight, including the exact hot tail."""
    shore_type = PrivateGateShore

    def logical_draw(self,rng,*,epsilon=Fraction(1,100)):
        eps = Fraction(epsilon)
        if not 0 < eps < 1:
            raise ValueError("positive accuracy below one required")
        if not 0 < self.law.q*self.fiber.logical_count <= 1:
            raise ValueError("positive-gap envelope exceeds the registered budget")
        return self.choose_logical(rng,eps/8)

    def draw_exact(self,rng,work=None):
        """The equality correction compares full feasible logical grounds, before naming."""
        work = Work() if work is None else work
        def ground():
            return exact_shore(self.shores,rng,work).draw_exact(rng,work)
        def feasible(x):
            return all((x & scope).bit_count()%2==rhs for _,scope,rhs in self.fiber.logical)
        word = thermal(self.law.N,self.law.q,self.law.floor,feasible,
                       self.law.energy,ground,rng,work)
        return self.fiber.lift(word,rng)


def draw_numbered_private_gates(printed,pins,observations,rng,*,weight=None,epsilon=None):
    reader = NumberedCyclicSAT(printed)
    model = ReceivedPrivateGates(reader,pins,observations,weight=weight)
    named = model.draw_exact(rng) if epsilon is None else model.draw(rng,epsilon=epsilon)
    return reader.native.complete(named)
