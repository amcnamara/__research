"""One exceptional triangle. Read simultaneous vacancy at two adjacent closed targets.

Use 34 fresh copies of the same degree-five rooted amplifier. The only
nonempty boundary forces all six contacts off. Both physical signs read
occupation of either *target*, including only the empty-boundary sector.
"""
from fractions import Fraction as F

import networkx as nx

from a_passive_star_at_a_six_contact_prism_marker import signed
from one_open_triangle_at_the_degree_six_prism_marker import (
    Comparison,CycleContacts,estimate as earlier)


def join(g,touched):
    """Endpoints 0 and 1 must be joined. Start with their labelled meeting."""
    sigma = [None]*3
    def meet(u,v):
        i=len(sigma)
        sigma.extend((i,None,None))
        u.append(i+1)
        v.append(i+2)
    orbit={a:[] for a in g}
    x,y,w=[],[],[]
    meet(orbit[0],orbit[1])
    for v in touched:
        meet(x,orbit[v])
    unused=True
    # Keep the 34 branches contiguous in the first-appearance order.
    for u,v in sorted(g.edges(),key=max):
        if unused and {u,v}=={0,1}:
            unused=False
            continue
        meet(orbit[u],orbit[v])
    assert not unused
    meet(y,y)
    last=y.pop()
    meet(x,y)
    y.append(last)
    meet(x,w)
    def follow(a,b):
        assert a//3!=b//3
        sigma[a]=3*(b//3)+3-b%3
    for p in orbit.values():
        for i,j in zip(p,p[1:]+p[:1]):
            follow(i,j)
    for a,p,b in [(0,x,1),(1,y,0),(2,w,2)]:
        for i,j in zip([a]+p,p):
            follow(i,j)
        sigma[p[-1]]=b
    return CycleContacts.triangle_system(sigma)


def contacts(g,v):
    if (g.is_directed() or g.is_multigraph() or nx.number_of_selfloops(g)
            or v not in g or g.degree(v)>5 or not nx.is_connected(g)
            or any(not 2<=d<=6 for _,d in g.degree)):
        raise ValueError("need connected simple signal with an open port")
    h=nx.Graph([(0,1)])
    h.add_nodes_from(range(2,6))
    for star in range(6):
        for _ in range(5 if star<2 else 6):
            ids={w:j for j,w in enumerate(g,len(h))}
            h.add_edge(star,ids[v])
            h.add_edges_from((ids[a],ids[b]) for a,b in g.edges())
    return join(h,range(6))


def bit(u):
    """Physical XOR probability at the floor, given a single child's vacancy u."""
    return 2*u**5/(1+2*u**5+(1+u**6)**-4)


CUT=F(2519,8000)
SAFETY=F(1,10000)


class SixClosed(Comparison):
    def triangles(self):
        return 45+34*self.size()[1]

    def program(self,inverted):
        system=contacts(*self.signal())
        assert system.n==3*self.triangles()
        return signed(system,inverted).program


def estimate(g,eps,delta,ask):
    """Approximate relative counts from independent physical XOR sampler calls.

    Use physical(draw,...) in one_open_triangle_at_the_degree_six_prism_marker
    for actual costs. The old controller consumes a yes/no threshold decision.
    Its parent sample count uses a margin 50 times as large.
    """
    def compare(plan,trials):
        assert (plan.repeats,plan.tail)==(5,4)
        job=SixClosed(plan.base,plan.repeats,plan.tail)
        n=2500*trials
        hits=ask(job,n)
        if not 0<=hits<=n:
            raise ValueError("invalid number of XOR ones")
        return trials if CUT.denominator*hits>=CUT.numerator*n else 0
    return earlier(g,eps,delta,compare,error=F(1,4))
