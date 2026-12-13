"""Calibrate one silent contact on simple bipartite seven-regular flag graphs.

Each boundary slot is connected to its reflection through a disjoint chain.
The rounded odds are used only in choosing the finite graph. No weights
or external spin assignments are sent to the sampler.
"""

from dataclasses import dataclass
from fractions import Fraction as F
from functools import cache
from math import ceil

import networkx as nx

from pricing_a_single_silent_rotation_on_seven_regular_conflicts import attach,schedule
from two_bipartite_ports_at_a_seven_regular_prism_rotation import couple,parameters,unit_contacts
from unit_degree_seven_at_a_both_absent_prism_rotation import center,checked


ACTIVITY = F(77,100)
LEFT,RIGHT = F(11,250),F(19,25)
LIMIT = F(21,25)


def limb_slots(height):
    return 6**height


def add_limb(g,v,height):
    """At height zero the unused slot itself goes to a reflected chain."""
    if height:
        child = len(g)
        g.add_edge(v,child)
        for _ in range(6):
            add_limb(g,child,height-1)


@cache
def sides(length):
    if length<3:
        raise ValueError("the calibrated range uses at least three cells")
    x = parameters(length)[0]
    scale = 1<<(2*length+32)
    assert F(372,1000)<x<F(373,1000)
    h = x
    for _ in range(8):
        h = F(scale//(1+h)**6,scale)
    low = F(scale//(1+h)**6,scale)
    assert F(727,1000)<h<F(731,1000) and F(37,1000)<low<F(38,1000)
    gains = tuple((1+h)**(-j)*(1+low)**(j-5) for j in range(6))
    assert gains[0]<LIMIT and gains[-1]/(1+RIGHT)<LEFT<RIGHT<gains[0]/(1+LEFT)
    assert (1+h)/(1+low)<(1+RIGHT)/(1+LEFT)
    return x,gains


@dataclass(frozen=True)
class Arm:
    length: int
    digits: tuple

    def slots(self):
        return 1+sum(j*limb_slots(8)+(5-j)*limb_slots(9) for j in self.digits)

    def order(self):
        return (self.slots()-1)//5

    def odds(self):
        x,gains = sides(self.length)
        n,d = x.as_integer_ratio()
        for j in reversed(self.digits):
            a,b = gains[j].as_integer_ratio()
            n,d = a*d,b*(n+d)
        return F(n,d)

    def enclosure(self):
        """Enclose the proxy odds without a large final gcd."""
        x,gains = sides(self.length)
        scale = 1<<(2*self.length+32)
        m = scale*x.numerator//x.denominator
        for j in reversed(self.digits):
            a,b = gains[j].as_integer_ratio()
            m = a*scale**2//(b*(scale+m))
        # Each step is LIMIT-Lipschitz and introduces error at most 1/scale.
        assert 7*(1-LIMIT)>=1
        return F(max(0,m-7),scale),F(min(scale,m+7),scale)

    def plant(self,g,v):
        for j in self.digits:
            w = len(g)
            g.add_edge(v,w)
            for i in range(5):
                add_limb(g,w,8 if i<j else 9)
            v = w


def path_bound(tolerance):
    assert 0<tolerance<1 and LIMIT**4<F(1,2)
    return 4*ceil(2/tolerance).bit_length()


def arm(length,k,target,tolerance):
    """Choose y in the path range with (1+y)^(-k) close to target."""
    lo,hi = LEFT,RIGHT
    if not ((1+hi)**(-k)<target<(1+lo)**(-k) and 0<tolerance<1):
        raise ValueError("unavailable arm product")
    while hi-lo>tolerance/2:
        x = (lo+hi)/2
        if (1+x)**(-k)<target:
            hi = x
        else:
            lo = x
    n,d = ((lo+hi)/2).as_integer_ratio()
    base,gains = sides(length)
    digits = []
    error = F(1)
    while error>tolerance/2:
        # Test the exact inverse by cross multiplication. Unreduced
        # numerators and denominators grow additively in bit length.
        for i,g in enumerate(gains):
            a,b = g.as_integer_ratio()
            bottom = b*n
            top = a*d-bottom
            if (LEFT.numerator*bottom<=LEFT.denominator*top and
                    RIGHT.denominator*top<=RIGHT.numerator*bottom):
                n,d = top,bottom
                digits.append(i)
                break
        else:
            raise ArithmeticError("uncovered arm target")
        error *= LIMIT
    assert len(digits)<=path_bound(tolerance) and LEFT<=base<=RIGHT
    return Arm(length,tuple(digits))


@dataclass(frozen=True)
class Plan:
    tau: F
    tolerance: F
    depth: int
    length: int
    limit: int
    allowance: F
    cut: F
    trials: int

    def source_arm(self,k):
        if not 1<=k<=6:
            raise ValueError("the source vertex must have degree one through six")
        return arm(self.length,k,ACTIVITY,self.tolerance)

    def gain(self,z):
        if not F(1,2)<=z<=1:
            raise ValueError("vacancy comparison out of range")
        return arm(self.length,5,center(self.tau/128)/z,self.tolerance)


def plan(n,relative,failure,slack=None):
    relative,failure = F(relative),F(failure)
    if n<1 or not 0<relative<1 or not 0<failure<1:
        raise ValueError("invalid positive instance size or error")
    tau = relative/(64*n)
    tolerance = tau/(256*n)
    budget = n*ceil(1/tau).bit_length()
    depth,cut,trials = schedule(tau,ceil(budget/failure).bit_length(),slack)
    allowance = F(1,32) if slack is None else F(slack)
    limit = 6**depth*(6*n+5)*(1+5*path_bound(tolerance)*6**9)
    length = max(3,ceil(4096*limit/allowance).bit_length()//2+1)
    assert 4096*limit*F(1,4**length)<allowance
    return Plan(tau,tolerance,depth,length,limit,allowance,cut,trials)


@dataclass(frozen=True)
class Probe:
    graph: nx.Graph  # one source component labelled 0,...,h-1 with terminal zero
    arms: tuple      # index k describes the replacement at k missing slots

    def sites(self):
        for v,d in self.graph.degree:
            yield v,7-d-int(v==0),self.arms[7-d]

    def size(self):
        order,slots = len(self.graph),0
        for _,multiplicity,a in self.sites():
            order += multiplicity*a.order()
            slots += multiplicity*a.slots()
        return order,slots

    def restore(self,u):
        lo,hi = self.arms[7-self.graph.degree(0)].enclosure()
        factor = 1/(1+(lo+hi)/2)
        return u/(u+(1-u)*factor)

    def build(self):
        g = self.graph.copy()
        for v,multiplicity,a in self.sites():
            for _ in range(multiplicity):
                a.plant(g,v)
        return g


def probe(g,v,arms):
    labels = [v]+sorted(nx.node_connected_component(g,v)-{v},key=repr)
    h = nx.relabel_nodes(g.subgraph(labels),{u:i for i,u in enumerate(labels)})
    if not checked(h,1,6) or not nx.is_bipartite(h):
        raise ValueError("need a nontrivial connected bipartite component")
    return Probe(h,arms)


@dataclass(frozen=True)
class Query:
    source: Probe
    arm: Arm
    levels: int

    def size(self):
        order,slots = self.source.size()
        n = 6**self.levels
        half = (n-1)//5+n*(1+order+5*self.arm.order())
        chains = n*(slots+5*self.arm.slots())
        total = 2*half+14*self.arm.length*chains
        return chains,total,7*total//2

    def skeleton(self):
        base = self.source.build()
        half = nx.Graph()
        def vertex(depth):
            v = len(half)
            half.add_node(v)
            if depth:
                for _ in range(6):
                    half.add_edge(v,vertex(depth-1))
            else:
                u = attach(half,base,0)
                half.add_edge(v,u)
                for _ in range(5):
                    self.arm.plant(half,v)
            return v
        root = vertex(self.levels)
        assert root==0
        return half

    def contacts(self):
        graph = self.skeleton()
        pairs = couple(graph,0,self.arm.length)
        assert len(pairs)==self.size()[2]
        return pairs

    def program(self,inverted=True):
        return unit_contacts(self.contacts(),inverted=inverted).program


def estimate(g,relative,failure,query,*,slack=None):
    """Relative count at 77/100 with a fixed-error two-name sampler.

    query(job,trials) returns the count of observed 00 memberships after
    undoing the known physical sign, as in the older physical adapter.
    """
    if (g.is_multigraph() or g.is_directed() or nx.number_of_selfloops(g)
            or any(d>6 for _,d in g.degree) or not nx.is_bipartite(g)):
        raise ValueError("need a simple bipartite source of maximum degree six")
    cfg = plan(max(1,len(g)),relative,failure,slack)
    arms = (None,)+tuple(cfg.source_arm(k) for k in range(1,7))
    gains = {}
    h = g.copy()
    result = F(1)
    while h:
        v = next(iter(h))
        if not h.degree(v):
            result *= 1+ACTIVITY
            h.remove_node(v)
            continue
        current = probe(h,v,arms)
        lo,hi = F(1,2),F(1)
        while hi-lo>cfg.tau:
            z = (lo+hi)/2
            if z not in gains:
                gains[z] = cfg.gain(z)
            job = Query(current,gains[z],cfg.depth)
            assert job.size()[0]<=cfg.limit
            hits = query(job,cfg.trials)
            if not 0<=hits<=cfg.trials:
                raise ValueError("invalid number of hits")
            if hits>=cfg.cut*cfg.trials:
                hi = z
            else:
                lo = z
        result /= min(1,max(F(1,2),current.restore((lo+hi)/2)))
        h.remove_node(v)
    return result
