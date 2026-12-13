"""One marked edge of one conflict graph, inside one surviving prism shore."""

from fractions import Fraction as F
from itertools import product
from math import ceil
from random import Random
from types import SimpleNamespace

import networkx as nx

from bipartite_counts_from_two_ground_shores_of_a_measured_prism import numbered,recover
from rotations_of_two_routed_colors_at_ranked_prism_joins import RotationFactors,take
from unit_independent_sets_with_a_both_absent_prism_marker import unit_contacts


def reduced(g):
    """Discard isolated vertices, whose two choices are restored by the caller."""
    if g.is_directed() or g.is_multigraph() or not nx.is_bipartite(g):
        raise ValueError("expected a simple bipartite graph")
    side = nx.bipartite.color(g)
    return tuple(tuple(i for i in g if side[i]==b and g[i]) for b in (0,1))


def mirror(g,r,t,d=4,*,pad=None):
    """Return contacts with the XY edge first. No count is supplied.

    d=0 directly links each root to its bank. d>0 inserts d other
    neighbors of each root. The two banks have no common vertex.
    """
    left,right = reduced(g)
    if not left or min(r,t)<1 or d<0:
        raise ValueError("remove empty comparisons")
    if pad is None:
        pad = t
    if pad<t:
        raise ValueError("calibration exceeds fixed file capacity")
    contacts = [(0,1)]
    for v in (0,1):
        bank = [(v,0,j) for j in range(t)]
        if d:
            adj = [(v,1,j) for j in range(d)]
            contacts.extend((v,w) for w in adj)
            contacts.extend(product(adj,bank))
        else:
            contacts.extend((v,w) for w in bank)
        for i in range(r):
            a = {x:(v,2+i,x) for x in left}
            b = {x:(v,2+i,x) for x in right}
            contacts.extend(product(bank,b.values()))
            for x,y in product(left,right):
                uv = (a[x],b[y]) if g.has_edge(x,y) else (bank[0],b[y])
                contacts.extend((uv,uv))
        slack = (pad-t)*(r*len(right)+max(1,d))
        contacts.extend([(bank[0],b[right[0]])]*slack)
    return tuple(contacts)


def counts(z,left,r,t,d):
    """Audit formula for the reduced graph, in marker-membership order."""
    q = z**r
    b = ((1<<t)-1)<<(r*left)
    off,on = ((1<<d)*q+b,q+b) if d else (q+b,q)
    return 2*off*on,off*off


def parameters(n,relative,failure,slack,d):
    """slack is any positive lower bound on the half-width minus oracle TV."""
    relative,failure,slack = map(F,(relative,failure,slack))
    width = F(2,3)-(F(2,(1<<d)+2) if d else 0)
    if not (n>=1 and 0<relative<1 and 0<failure<1 and 0<2*slack<=width):
        raise ValueError("invalid precision or error model")
    # Off the b-wide ambiguity band, the floor error is at most 2^(d+2-b).
    b = d+2
    while F(1,1<<(b-d-2))>slack/4:
        b += 1
    r = ceil(8*(b+1)/relative)
    comparisons = (r*n).bit_length()
    trials = ceil(2*ceil(comparisons/failure).bit_length()/slack**2)
    return b,r,trials


def from_thresholds(n,relative,failure,prepare,*,slack=F(1,36),d=4):
    """Estimate Z/2^|left|. Calls prepare(r,t,pad) once per threshold."""
    _,r,trials = parameters(n,relative,failure,slack,d)
    threshold = F(1,3)+(F(1,(1<<d)+2) if d else 0)
    lo,hi = 0,1+r*n
    while hi-lo>1:
        t = (lo+hi)//2
        bit = prepare(r,t,r*n)
        hits = sum(bit() for _ in range(trials))
        del bit
        if (hits>trials*threshold)==(d==0):
            lo = t
        else:
            hi = t
    # Recover Z/2^|left| by the existing integer root operation.
    return recover(n,r,lambda i:i<=lo)


def estimate_count(g,relative,failure,sample_xor,*,slack=F(1,36),d=4,decorated=False):
    """Reference reduction with explicit repetitions. Each call must be fresh."""
    _,right = reduced(g)
    if not right:
        return F(1<<len(g))

    def prepare(r,t,pad):
        contacts = mirror(g,r,t,d,pad=pad)
        job = unit_contacts(contacts).program.prism()
        query = numbered(SimpleNamespace(job=job),Random(33191),decorated)
        return lambda:sample_xor(*query)

    return from_thresholds(len(right),relative,failure,prepare,slack=slack,d=d)*(
        1<<(len(g)-len(right)))


class BipartiteRotation(RotationFactors):
    """Recognize the untied unit class from the acquired triples alone."""

    def __init__(self,triples,marker):
        super().__init__(triples,marker)
        self.graph = g = nx.Graph()
        g.add_nodes_from(self.weights)
        g.add_edges_from(self.edges)
        if (len(self.edges)!=len(self.tables) or self.circuits!=len(g)
                or not nx.is_bipartite(g)):
            raise ValueError("requires two untied nominations and bipartite conflicts")
        ports,options = self.tables[self.at]
        if marker not in options[0,0][0]:
            raise ValueError("not a both-absent marker")
        self.ports = ports

    def branches(self):
        g = self.graph
        for pins in ((1,0),(0,1),(0,0)):
            present = {x for x,k in zip(self.ports,pins,strict=True) if k}
            remove = set(self.ports)
            for x in present:
                remove.update(g[x])
            yield present,g.subgraph(set(g)-remove).copy()

    def conditioned(self,count):
        """Three induced bipartite counts, then a ground selection callable."""
        branches = list(self.branches())
        weight = [count(h) for _,h in branches]

        def draw(rng):
            active,h = branches[take(rng,weight)]
            active = active.copy()
            h = h.copy()
            while h:
                x = next(iter(h))
                adjacent = set(h[x])
                h.remove_node(x)
                yes = h.copy()
                yes.remove_nodes_from(adjacent)
                if take(rng,[count(h),count(yes)]):
                    active.add(x)
                    h = yes
            return tuple(sorted(e for pair,options in self.tables
                                for e in options[tuple(int(x in active) for x in pair)][0]))

        return (sum(weight[:2]),weight[2]),draw


def draw_exterior(model,rng,oracle,error):
    """oracle(simple_bipartite_graph,relative,failure) returns a rational estimate."""
    if not 0<error<1:
        raise ValueError("invalid sampling precision")
    source = BipartiteRotation(model.triples,model.marker)
    eta = F(error)/(128*(len(source.graph)+3))

    def count(h):
        if not h:
            return 1
        return min(1<<len(h),max(1,round(oracle(h,eta,eta))))

    weights,sample = source.conditioned(count)
    return model.draw(weights,sample,rng)
