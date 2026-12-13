"""Smaller edge-deletion comparisons for a regular bipartite source.

Each side position ends directly in one chain or in a vertex bearing six.
The external chain entries here are exact. Only target inverses are rounded.
"""

from dataclasses import dataclass
from fractions import Fraction as F
from functools import cache
from math import ceil

import networkx as nx

from measuring_one_silent_contact_in_a_regular_bipartite_prism import Query,add_limb
from pricing_a_single_silent_rotation_on_seven_regular_conflicts import schedule
from two_bipartite_ports_at_a_seven_regular_prism_rotation import parameters
from unit_degree_seven_at_a_both_absent_prism_rotation import center


LEFT,RIGHT = F(573,4000),F(87,200)


@cache
def fields(length):
    if length<3:
        raise ValueError("at least three cells per chain")
    x,_ = parameters(length)
    r = 1/(1+x)
    s = 1/(1+r**6)
    a = tuple(r**j*s**(5-j) for j in range(6))
    assert F(37265,100000)<x<F(373,1000)
    assert r>F(72,100) and F(119,100)<s/r<(1+RIGHT)/(1+LEFT)
    assert a[0]<F(1,2) and a[5]/(1+RIGHT)<LEFT<RIGHT<a[0]/(1+LEFT)
    return r,s,a


@dataclass(frozen=True)
class ShortArm:
    length: int
    digits: tuple

    def order(self):
        return sum(6-j for j in self.digits)

    def slots(self):
        return 1+5*self.order()

    def plant(self,g,v):
        for j in self.digits:
            w = len(g)
            g.add_edge(v,w)
            for _ in range(5-j):
                add_limb(g,w,1)
            # j other missing slots go directly to their reflected chain.
            v = w

    def bounds(self,bits=144):
        x = parameters(self.length)[0]
        gains = fields(self.length)[2]
        scale = 1<<bits
        lo,hi = int(scale*x),ceil(scale*x)
        for j in reversed(self.digits):
            a,b = gains[j].as_integer_ratio()
            num = a*scale**2
            lo,hi = num//(b*(scale+hi)),-(-num//(b*(scale+lo)))
        return F(lo,scale),F(hi,scale)


def gain(length,z,tau):
    if not F(1,2)<=z<=1 or not 0<tau<=F(1,8):
        raise ValueError("invalid vacancy target")
    d = ceil(4096/tau).bit_length()
    grid = 1<<d
    target = center(tau/128)/z
    a,b = LEFT,RIGHT
    assert (1+b)**-5<target<(1+a)**-5
    while (b-a)*grid>1:
        t = (a+b)/2
        if (1+t)**-5<target:
            b = t
        else:
            a = t
    x = (a+b)/2
    choices = fields(length)[2]
    digits = []
    for _ in range(d):
        for j,g in enumerate(choices):
            # Keep the exact multiplicative constants and small denominators
            # for the next target, even at the ends of the interval.
            denom = g.denominator*x.numerator
            numer = g.numerator*x.denominator-denom
            if (LEFT.numerator*denom<=LEFT.denominator*numer and
                    RIGHT.denominator*numer<=RIGHT.numerator*denom):
                x = max(LEFT,F(grid*numer//denom,grid))
                digits.append(j)
                break
        else:
            raise ArithmeticError("missing inverse")
    return ShortArm(length,tuple(digits))


@dataclass(frozen=True)
class Open:
    graph: nx.Graph

    def size(self):
        return len(self.graph),7*len(self.graph)-2*self.graph.number_of_edges()-1

    def build(self):
        return self.graph.copy()


def cut(h,x,y,tilted):
    g = h.copy()
    g.remove_edge(x,y)
    comp = nx.node_connected_component(g,x)
    ids = {v:i for i,v in enumerate([x]+[u for u in g if u in comp and u!=x])}
    body = nx.relabel_nodes(g.subgraph(comp),ids)
    if tilted and y in comp:
        body.add_edge(ids[y],len(body))
    assert body.degree(0)<=6 and nx.is_bipartite(body)
    return Open(body)


def restore(u,r):
    return u/(u+(1-u)*r)


def ratio(p,q,w,r,s):
    t = s/r
    joint = (w*(t+(1-t)*q)-t*p)/(1-t)
    return (p+q+(r-2)*joint)/r


def settings(n,relative,failure,slack):
    if not n or not 0<relative<1 or not 0<failure<1:
        raise ValueError("invalid source order or errors")
    m = 7*n//2
    tau = F(relative)/(1024*m)
    budget = 3*m*ceil(1/tau).bit_length()
    depth,pivot,trials = schedule(tau,ceil(budget/F(failure)).bit_length(),slack)
    allowance = F(1,32) if slack is None else F(slack)
    per_arm = 1+30*ceil(4096/tau).bit_length()
    reserve = 6**depth*(7*(n+1)+5*per_arm)
    length = max(3,ceil(4096*reserve/allowance).bit_length()//2+1)
    assert 4096*reserve*F(1,4**length)<allowance
    return tau,depth,pivot,trials,reserve,length


def estimate(g,relative,failure,query,*,slack=None):
    """Relative count of independent sets, all input fugacities one."""
    if (g.is_multigraph() or g.is_directed() or nx.number_of_selfloops(g)
            or any(d!=7 for _,d in g.degree) or not nx.is_bipartite(g)
            or not 0<relative<1 or not 0<failure<1):
        raise ValueError("need a simple bipartite seven-regular graph and valid errors")
    if not g:
        return F(1)
    tau,depth,pivot,trials,reserve,length = settings(len(g),relative,failure,slack)
    r,s,_ = fields(length)
    cache_by_z = {}
    def price(o):
        lo,hi = F(1,2),F(1)
        while hi-lo>tau:
            z = (lo+hi)/2
            if z not in cache_by_z:
                cache_by_z[z] = gain(length,z,tau)
            job = Query(o,cache_by_z[z],depth)
            assert job.size()[0]<=reserve
            k = query(job,trials)
            if not 0<=k<=trials:
                raise ValueError("invalid number of hits")
            if k>=pivot*trials:
                hi = z
            else:
                lo = z
        return restore((lo+hi)/2,r)
    h = g.copy()
    result = (1+r**7)**len(g)
    for x,y in g.edges:
        p = price(cut(h,x,y,False))
        q = price(cut(h,y,x,False))
        w = price(cut(h,x,y,True))
        result *= min(F(7,5),max(F(1,2),ratio(p,q,w,r,s)))
        h.remove_edge(x,y)
    return result
