"""One missed target. Seven distinct surviving path contacts. Three active keys.

The free endpoint may stay occupied even when all seven contacts are
vacant. At the registered mean the marker reads either endpoint occupied.
"""
from dataclasses import replace
from fractions import Fraction as F

import networkx as nx

from a_passive_star_at_a_six_contact_prism_marker import signed
from one_open_triangle_at_the_degree_six_prism_marker import (
    Comparison,CycleContacts,estimate as earlier)


def join(g):
    """Only the fixed flag at the first meeting measures the adjacent pair."""
    if set(range(8))-set(g) or not g.has_edge(0,1):
        raise ValueError("expected endpoints 0,1 and six more centers")
    sigma=[None]*3
    def meet(u,v):
        i=len(sigma)
        sigma.extend((i,None,None))
        u.append(i+1)
        v.append(i+2)
    orbit={i:[] for i in g}
    x,y,w=[],[],[]
    meet(orbit[0],orbit[1])
    for i in range(1,8):
        meet(x,orbit[i])
    # Introduce the bridge of each repeated graph together with its interior.
    for i,j in sorted(g.edges(),key=max):
        if {i,j}!={0,1}:
            meet(orbit[i],orbit[j])
    meet(y,y)
    last=y.pop()
    meet(y,w)
    meet(y,w)
    y.append(last)

    def follow(i,j):
        assert i//3!=j//3
        sigma[i]=3*(j//3)+3-j%3
    for p in orbit.values():
        assert len(p)>=2
        for a,b in zip(p,p[1:]+p[:1]):
            follow(a,b)
    for i,p,j in [(0,x,1),(1,y,0),(2,w,2)]:
        for a,b in zip([i]+p,p):
            follow(a,b)
        sigma[p[-1]]=j
    return CycleContacts.triangle_system(sigma)


def contacts(g,v):
    if (g.is_directed() or g.is_multigraph() or nx.number_of_selfloops(g)
            or v not in g or g.degree(v)>5 or not nx.is_connected(g)
            or any(not 2<=d<=6 for _,d in g.degree)):
        raise ValueError("need connected simple signal with an open port")
    h=nx.Graph([(0,1)])
    h.add_nodes_from(range(2,8))
    for i in range(8):
        for _ in range(5 if i<2 else 6):
            ids={w:j for j,w in enumerate(g,len(h))}
            h.add_edge(i,ids[v])
            h.add_edges_from((ids[a],ids[b]) for a,b in g.edges())
    return join(h)


def bit(u,active=3):
    """XOR probability given vacancy u at each fresh root."""
    t=u**5*(1+1/(1+active/(1+u**6)**6))
    return t/(1+t)


CUT=F(3284,10000)
SAFETY=F(21,10000)
SCHEMES={"full":(80,CUT,SAFETY,6),"short":(64,F(328046,10**6),F(28,10**5),319)}


class Seven(Comparison):
    def triangles(self):
        return 58+46*self.size()[1]

    def program(self,inverted):
        system=contacts(*self.signal())
        assert system.n==3*self.triangles()
        return signed(system,inverted).program


def estimate(g,eps,delta,ask,*,mode="full"):
    """Retain the old insertion schedule. Use six batches at full depth.

    ask(job,n) returns hits in n independent physical draws of the tapped
    XOR as in one_open_triangle_at_the_degree_six_prism_marker.physical.
    """
    depth,cut,_,multiplier=SCHEMES[mode]
    def compare(plan,trials):
        assert (plan.repeats,plan.tail)==(5,4)
        power=plan.base.amplifier
        assert power>=80 and power%2==0
        job=Seven(replace(plan.base,amplifier=power-80+depth),5,4)
        n=multiplier*trials
        hits=ask(job,n)
        if not 0<=hits<=n:
            raise ValueError("invalid number of XOR ones")
        return trials if cut.denominator*hits>=cut.numerator*n else 0
    return earlier(g,eps,delta,compare,error=F(1,4))
