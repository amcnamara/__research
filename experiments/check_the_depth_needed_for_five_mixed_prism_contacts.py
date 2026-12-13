"""Equal short observations can straddle a half. The full tree shapes differ."""
import networkx as nx

from check_vacancy_ratios_at_four_prism_orbits import (
    CycleContacts,ExactPaths,regular)
from four_closed_orbits_at_one_measured_prism_triangle import Ratios
from one_inactive_distribution_at_five_closed_prism_contacts import (
    F,FiveContacts,outward)


def extremes(h):
    """Ordered child calculation for regular trees stopped at h and h+1."""
    a,b = F(1,32),F(1)
    for _ in range(h-1):
        a,b = outward((1+b)**-5,(1+a)**-5)
    # The lower and upper extreme endpoints are each within this much.
    err = F(1+6*sum(5**i for i in range(h)),10**24)
    lo,hi = outward((1+b)**-6,(1+a)**-6)
    return lo,hi,err


def absence(first,rest,k):
    return 1/(1+first+k/(1+rest)**4)


def radii():
    for h,k in ((3,3),(8,2),(9,2)):
        lo,hi,e = extremes(h)
        low = absence(lo+e,hi-e,k)-absence(hi-e,lo+e,k)
        high = absence(lo,hi,k)-absence(hi,lo,k)
        print("h,signals,gap",h,k,float(low),float(high))
        assert (low>F(1,2)) if h<=8 else (high<F(1,2))


def frame(g,roots):
    """Link also the three untouched trees by one disabled orbit."""
    sigma = [None]*3
    orbit = {v:[] for v in g}
    x,y,w,link = [],[],[],[]
    def pair(a,b):
        j = len(sigma)
        sigma.extend((j,None,None))
        a.append(j+1)
        b.append(j+2)
    def send(i,j):
        assert i//3!=j//3
        sigma[i] = 3*(j//3)+3-j%3
    for v in roots:
        pair(x,orbit[v])
    for u,v in g.edges():
        pair(orbit[u],orbit[v])
    # A closed orbit containing both moving positions of a triangle
    # is forced off. Separate these two positions inside its cyclic order.
    pair(link,link)
    last = link.pop()
    for comp in nx.connected_components(g):
        pair(orbit[max(comp)],link)
    link.insert(5,last)
    for row in [link,*orbit.values()]:
        for a,b in zip(row,row[1:]+row[:1]):
            send(a,b)
    pair(y,y)
    last = y.pop()
    for _ in range(2):
        pair(y,w)
    y.append(last)
    for i,row,end in ((0,x,1),(1,y,0),(2,w,2)):
        for a,b in zip([i]+row,row):
            send(a,b)
        sigma[row[-1]]=end
    return CycleContacts.triangle_system(sigma)


def runs():
    short,a,l = regular(3)
    long,b,u = regular(4)
    b = [i+len(short) for i in b]
    g = nx.disjoint_union(short,long)
    for i,j in list(nx.Graph(g).edges()):
        if g.number_of_edges(i,j)==1:
            g.add_edge(i,j)
    # Every root sees the same doubled radius-three multigraph.
    prior = Ratios({v:set(g[v]) for v in g})
    assert len({prior.vacancy(v,set()) for v in a+b})==1
    rates = []
    for roots,expect in ((a[:1]+b,absence(l,u,3)),(b[:1]+a,absence(u,l,3))):
        h = frame(g,roots)
        j = 9*(h.n+3)
        s = FiveContacts(h.triples,j)
        assert s.disabled.bit_count()==1
        assert len(s.contacts)==5 and s.absence[0]<=expect<=s.absence[1]
        exact = ExactPaths(h.triples,j)
        x,y = exact.counts
        assert not exact.cut and F(y,x+y)==expect
        print("labels,truth,range,work",len(h.triples),float(expect),
              tuple(map(float,s.absence)),s.ratios.stats)
        rates.append(expect)
        del s,exact,h
    assert rates[0]-rates[1]>F(528,1000)
    print("matched three-layer gap",float(rates[0]-rates[1]))


if __name__=="__main__":
    radii()
    runs()
