"""Two separate arms for one acquired rotation marker, with a local degree promise."""

from dataclasses import dataclass,replace
from fractions import Fraction as F
from functools import lru_cache
from math import ceil
from random import Random
from types import SimpleNamespace

import networkx as nx

from bipartite_counts_from_two_ground_shores_of_a_measured_prism import numbered,recover
from eight_layers_of_weighted_flags_at_the_two_route_prism_marker import active_graph
from receiving_colored_prism_joins_from_numbered_measurements import ReceivedJoin
from rotations_of_two_routed_colors_at_ranked_prism_joins import RotationFactors
from two_route_marker_odds_without_counting_prism_completions import marker_bounds
from unit_independent_sets_with_a_both_absent_prism_marker import unit_contacts


@lru_cache(None)
def arm(h,b=5):
    if h<0 or b<1:
        raise ValueError("expected a nonnegative height and positive branching")
    a,c = 1,1
    for _ in range(h):
        a,c = (a+c)**b,a**b
    return a,c


@lru_cache(None)
def expanded(h,b=5,terminal=None):
    """h ordinary levels above the parents of the bank-facing leaves."""
    if terminal is None:
        return arm(h+1,b)
    if hasattr(terminal,"counts"):
        return terminal.counts(h,b)
    if terminal<1 or h<0 or b<1:
        raise ValueError("invalid tree profile")
    x,y = 1<<terminal,1
    for _ in range(h):
        x,y = (x+y)**b,x**b
    return x,y


def cross(h,b=5,terminal=None):
    """Signed difference numerator, midpoint numerator and common denominator."""
    u,v = arm(h,b)
    x,y = expanded(h,b,terminal)
    left,right = 2*v*(x+2*y),2*y*(u+2*v)
    return right-left,left+right,2*(u+2*v)*(x+2*y)


def gap(h,b=5,terminal=None):
    diff,_,den = cross(h,b,terminal)
    return F(2*abs(diff),den)


def shift(h,b=5,terminal=None):
    small,big = arm(h,b)[0],expanded(h,b,terminal)[0]
    k = big.bit_length()-small.bit_length()
    return k+int(big>(small<<k))


def bounded_region(w,adj,ports,h,outer_degree=6):
    """Check distinct neighbors on the entire specified ball, before unfolding."""
    if h<0 or outer_degree<6:
        raise ValueError("negative radius or final cap below six")
    x,y = ports
    if y not in adj[x] or x not in adj[y]:
        raise ValueError("positive edge required")
    fresh,seen = set(ports),set()
    for distance in range(h+1):
        cap = outer_degree if distance==h else 6
        if any(len(adj[v])>cap for v in fresh):
            raise ValueError("degree above layer cap inside requested radius")
        seen.update(fresh)
        fresh = {a for v in fresh for a in adj[v]}-seen
        if not fresh:
            break
    return seen


def rotation(w,adj,ports,h,outer_degree=6,*,prefer_unit=False):
    """Exact rational interval for 00. External degrees have no upper bound."""
    bounded_region(w,adj,ports,h,outer_degree)

    def odds(v,deleted,left):
        kids = sorted(adj[v]-deleted)
        if not kids:
            return w[v],w[v]
        if not left:
            # Condition the first child on previous removals only. Each
            # residual neighbor is vacant with conditional probability >=1/2.
            u = kids[0]
            if prefer_unit:
                # An extra incoming unit parent remains usable even after
                # other incident branches have been conditionally deleted.
                u = next((a for a in kids if w[a]==1 and len(adj[a])<=6),u)
            witness = w[u]/(1<<len(adj[u]-deleted-{v}))
            return w[v]/(1<<len(kids)),w[v]/(1+witness)
        missing = deleted|{v}
        lo = hi = w[v]
        for u in kids:
            a,b = odds(u,missing,left-1)
            lo,hi = lo/(1+b),hi/(1+a)
            missing.add(u)
        return lo,hi

    x,y = ports
    a,b = odds(x,{y},h)
    c,d = odds(y,{x},h)
    return 1/(1+b+d),1/(1+a+c)


def guarded_coin(received,h,outer_degree=6,*,prefer_unit=False):
    old = marker_bounds(received.triples,received.marker)
    if old.kind!="00" or not all(old.activity):
        return old,old.coin(received)
    f = RotationFactors(received.triples,received.marker)
    ports,_ = f.tables[f.at]
    lo,hi = rotation(*active_graph(f),ports,h,outer_degree,prefer_unit=prefer_unit)
    a,b = old.refined
    bounds = replace(old,refined=(max(a,lo),min(hi,b)))
    if bounds.refined[0]>bounds.refined[1]:
        raise ArithmeticError("disjoint enclosures")
    return bounds,bounds.coin(received)


def sample(reader,pins,pairs,tap,rng,h=8,outer_degree=6):
    received = ReceivedJoin(reader,pins,pairs,tap)
    return guarded_coin(received,h,outer_degree)[1].draw(rng)


def dimensions(n,edges,copies,bank,h,b=5,unwired=0,terminal=None):
    """Unwired old vertices all see one new opposite flag per arm."""
    if not (0<=unwired<n and copies>=1 and bank>=1):
        raise ValueError("nonempty addressed part and positive parameters required")
    leaves = (terminal.leaves(h,b) if hasattr(terminal,"leaves")
              else b**h*(b if terminal is None else terminal))
    steps = sum(b**i for i in range(1,h+1))+leaves
    vertices = 2*(1+steps+n*copies+bank+bool(unwired))
    cells = 1+2*(steps+copies*(edges+unwired)+bank*(leaves+copies*(n-unwired)))
    return vertices,cells


def contacts(graph,copies,bank,h=7,*,b=5,unwired=(),terminal=None):
    """Conflict-edge order. The marker itself has distance zero.
    The last constrained layer has terminal children per vertex (default b).
    The first bank link starts at distance h+1. All edges are distinct.
    """
    if graph.is_directed() or graph.is_multigraph() or nx.number_of_selfloops(graph):
        raise ValueError("simple graph required")
    A = set(unwired)
    if not A<=set(graph) or graph.subgraph(A).number_of_edges():
        raise ValueError("unwired set must be independent")
    n,k = dimensions(len(graph),graph.number_of_edges(),copies,bank,h,b,len(A),terminal)
    leaves = [(0,),(1,)]
    edges = [(leaves[0],leaves[1])]
    for side in range(2):
        level = [leaves[side]]
        for distance in range(h+1):
            next_level = []
            for v in level:
                width = b
                if distance==h and terminal is not None:
                    width = terminal.children(v[1:]) if hasattr(terminal,"children") else terminal
                for i in range(width):
                    next_level.append(v+(i,))
                    edges.append((v,next_level[-1]))
            level = next_level
        gates = [(side,"gate",i) for i in range(bank)]
        edges.extend((v,g) for v in level for g in gates)
        for i in range(copies):
            ids = {v:(side,"copy",i,v) for v in graph}
            edges.extend((ids[u],ids[v]) for u,v in graph.edges())
            for v in graph:
                if v in A:
                    edges.append((ids[v],(side,"spare")))
                else:
                    edges.extend((ids[v],g) for g in gates)
    assert len(edges)==k
    return edges


def ratio_counts(z,a,n,copies,bank,h=7,*,b=5,terminal=None):
    """Comparator only. z denotes the true count on the nonisolated request.
    For a>0 use a bipartition into a and n-a vertices.
    """
    Q = z**copies+(1<<(copies*(n-a)) if a else 0)
    W = ((1<<bank)-1)*((1<<(copies*a))+1 if a else 1)
    u,v = expanded(h,b,terminal)
    x,y = arm(h,b)
    return Q*u+W*x,Q*v+W*y


def floor_xor(z,a,n,copies,bank,h=7,*,b=5,terminal=None):
    x,y = ratio_counts(z,a,n,copies,bank,h,b=b,terminal=terminal)
    return F(2*y,x+2*y)


@dataclass(frozen=True)
class Comparison:
    """The default precision is for h=7, quarter-error draws and a known slack."""
    h: int = 7
    slack: F = F(1,10000)
    outer_degree: int = 6
    profile: object = None

    def terminal(self):
        return self.outer_degree-1 if self.profile is None else self.profile

    def __post_init__(self):
        if self.h<0 or self.outer_degree<6:
            raise ValueError("invalid profile")
        diff,_,den = cross(self.h,terminal=self.terminal())
        if not 0<self.slack*den<=abs(diff):
            raise ValueError("slack outside the two-end gap")

    @property
    def band(self):
        bits = 3
        while F(1,1<<(bits-3))>self.slack/4:
            bits+=1
        return bits

    def schedule(self,n,eps,eta):
        eps,eta = F(eps),F(eta)
        if not (n>0 and 0<eps<1 and 0<eta<1):
            raise ValueError("invalid input or precision")
        r = ceil(8*(self.band+1)/eps)
        rounds = (r*n).bit_length()
        trials = ceil(2*ceil(rounds/eta).bit_length()/self.slack**2)
        return r,rounds,trials

    def search(self,n,r,answer):
        lo,hi = 0,1+r*n
        while hi-lo>1:
            j = (lo+hi)//2
            if answer(j):
                lo = j
            else:
                hi = j
        return recover(n,r,lambda j:j<=lo)

    def estimate(self,g,eps,eta,sample_xor,*,bipartite=False,decorated=False):
        """Uniform reduction given a fresh sampler at the numbered interface.
        The physical instance can be very large even at fixed h.
        """
        if g.is_directed() or g.is_multigraph() or nx.number_of_selfloops(g):
            raise ValueError("simple input graph required")
        a = {v for v in g if not g.degree(v)}
        base = g.subgraph(set(g)-a).copy()
        if not base:
            return F(1<<len(a))
        A = set()
        if bipartite:
            A = {v for v,c in nx.bipartite.color(base).items() if c==0}
        n = len(base)-len(A)
        r,_,trials = self.schedule(n,eps,eta)
        last = self.terminal()
        offset = shift(self.h,terminal=last)
        diff,num,den = cross(self.h,terminal=last)

        def test(j):
            edges = contacts(base,r,offset+j,self.h,unwired=A,terminal=last)
            program = unit_contacts(edges).program
            query = numbered(SimpleNamespace(job=program.prism()),Random(55101),decorated)
            hits = sum(sample_xor(*query) for _ in range(trials))
            return (hits*den>trials*num)==(diff>0)
        return (1<<(len(a)+len(A)))*self.search(n,r,test)
