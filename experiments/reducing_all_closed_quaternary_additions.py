"""Decide every closed degree-two signed addition source and construct an original named word."""

from fractions import Fraction as F
from itertools import permutations
from math import ceil
from random import SystemRandom

from root_support_on_mixed_quaternary_additions import (
    CertifiedTreeDraw, ClosedQuaternaryLaw, DIGITS, _pop, _put, convolve, point, quotient, suppress_regions,
)
from sampling_closed_quaternary_additions import port_sign


CROSSED = tuple(p for p in permutations(DIGITS) if (p[0]-p[2])%2)


def additive_noise(matrix):
    """Find the signed slope and independent output noise of this endpoint law."""
    for slope in (1,-1):
        if all(matrix[x][y]==matrix[0][(y-slope*x)%4] for x in DIGITS for y in DIGITS):
            return slope,matrix[0]
    return None


def contract_additive(charges,edges,u,v,slope,noise):
    """Solve the uniform tree digit at u and move its signed equation to v."""
    del edges[u,v]
    old = charges.pop(u)
    charges[v] = convolve(convolve(charges[v],tuple(old[-slope*x%4] for x in DIGITS)),noise)
    adjacent = [b if a==u else a for a,b in edges if u in (a,b)]
    for w in adjacent:
        matrix = _pop(edges,u,w)
        _put(edges,v,w,tuple(matrix[-slope*x%4] for x in DIGITS))


def reduce_component(charges,edges):
    """Return an exact singleton or a simple three-core of crossed-support edges."""
    charges,edges = dict(charges),dict(edges)
    while len(charges)>1:
        charges,edges = suppress_regions(charges,edges)
        if len(charges)==1:
            break
        for (u,v),matrix in edges.items():
            split = additive_noise(matrix)
            if split is not None:
                break
        else:
            if any(not any(all(matrix[x][p[x]] for x in DIGITS) for p in CROSSED)
                   for matrix in edges.values()):
                raise ValueError("an endpoint law lies outside the signed-source invariant")
            break
        contract_additive(charges,edges,u,v,*split)
    return charges,edges


def connected_pieces(charges,edges):
    adjacent = {v:set() for v in charges}
    for u,v in edges:
        adjacent[u].add(v)
        adjacent[v].add(u)
    remaining = set(charges)
    while remaining:
        sites = [remaining.pop()]
        for u in sites:
            new = adjacent[u] & remaining
            remaining -= new
            sites.extend(new)
        local = {v:charges[v] for v in sites}
        links = {(u,v):edges[u,v] for u in sites for v in adjacent[u] if u<v}
        yield local,links


class AllClosedQuaternaryLaw(CertifiedTreeDraw):
    """The caller supplies the shuffled source, including all mixed endpoint orders."""

    def __init__(self,rows,*,names=None):
        self.law = ClosedQuaternaryLaw(rows,names=names)
        self.ends = {}
        self.matrices = {}
        for edge in self.law.graph.edges:
            ends = []
            for v,j in self.law.graph.uses[edge]:
                frame = tuple(port_sign(j)*x%4 for x in self.law.tables[v].frames[j])
                ends.append((v,frame))
            (u,left),(v,right) = sorted(ends)
            frame = tuple(right[left.index(x)] for x in DIGITS)
            self.ends[edge] = (u,left,v,right)
            self.matrices[u,v] = tuple(tuple(F(y==t) for y in DIGITS) for t in frame)
        self.nonempty = self.feasible()

    def reduced(self,pins=None):
        pins = {} if pins is None else dict(pins)
        if not self.ends.keys()>=pins.keys() or any(type(x) is not int or x not in DIGITS for x in pins.values()):
            raise ValueError("pins must specify a received register and a four-valued digit")
        if not pins:
            yield reduce_component(*quotient(self.law))
            return
        shifts = [0]*self.law.n
        edges = dict(self.matrices)
        for edge,x in pins.items():
            u,left,v,right = self.ends[edge]
            shifts[u] += left[x]
            shifts[v] += right[x]
            del edges[u,v]
        charges = {v:point(z) for v,z in enumerate(shifts)}
        for component in connected_pieces(charges,edges):
            yield reduce_component(*component)

    def feasible(self,pins=None):
        for charges,edges in self.reduced(pins):
            if not edges and not next(iter(charges.values()))[0]:
                return False
        return True

    def witness(self,pins=None):
        chosen = {} if pins is None else dict(pins)
        if not self.feasible(chosen):
            return None
        for e in self.ends:
            if e not in chosen:
                for x in DIGITS:
                    chosen[e] = x
                    if self.feasible(chosen):
                        break
                else:
                    raise AssertionError("a feasible prefix lost all four extensions")
        return self.law.named_word(chosen)

    def draw(self,rng=None):
        if not self.nonempty:
            raise ValueError("the received closed network is infeasible")
        return super().draw(rng)

    def relative_named_count(self,epsilon,confidence_bits,*,rng=None):
        """Median of independent geometric-wait averages, then invert the acceptance."""
        epsilon = F(epsilon)
        if not 0<epsilon<1 or type(confidence_bits) is not int or confidence_bits<1:
            raise ValueError("use a relative error in (0,1) and a positive confidence bit count")
        if not self.nonempty:
            return F(0)
        rng = SystemRandom() if rng is None else rng
        successes = ceil(16/epsilon**2)
        batches = []
        for _ in range(8*confidence_bits+1):
            attempts = 0
            hits = 0
            while hits<successes:
                attempts += 1
                digits = (rng.randrange(4) for _ in self.law.chords)
                hits += self.law.tree_trial(digits) is not None
            batches.append(attempts)
        median = sorted(batches)[len(batches)//2]
        seeds = 4**len(self.law.chords) * 2**len(self.law.padding)
        return F(seeds*successes,median)
