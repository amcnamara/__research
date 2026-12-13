"""One measured rotation in a simple seven-regular unit graph.

A marked cell is one contact. All other contacts, including every edge of
each attachment, are separate cells. No fugacity is supplied to the reader.
"""

from dataclasses import dataclass
from fractions import Fraction as F
from math import ceil

import networkx as nx

from the_error_threshold_at_seven_contacts_per_prism_flag import calibrate
from unit_degree_seven_at_a_both_absent_prism_rotation import checked,center
from unit_independent_sets_with_a_both_absent_prism_marker import unit_contacts


def attach(g,base,point=0):
    """Disjoint copy with fresh consecutive labels. Return the designated root."""
    offset = len(g)
    g.add_nodes_from(range(offset,offset+len(base)))
    g.add_edges_from((offset+u,offset+v) for u,v in base.edges)
    return offset+point


def ports():
    # M. K9 with two incident edges and a matching of size three removed.
    mid = nx.complete_graph(9)
    mid.remove_edges_from(((0,1),(0,2),(3,4),(5,6),(7,8)))
    # L. K7 with its six nonroots capped by M.
    low = nx.complete_graph(7)
    for i in range(1,7):
        low.add_edge(i,attach(low,mid))
    # H. Three pairs of seven-cliques, joined at the six nonspecial positions.
    high = nx.empty_graph(1)
    for _ in range(3):
        a,b = (attach(high,nx.complete_graph(7)) for _ in range(2))
        high.add_edges_from((a+k,b+k) for k in range(1,7))
        high.add_edges_from([(0,a),(0,b)])
    return mid,low,high


MID,LOW,HIGH = ports()
R = F(4,5)
L = F(5,29)
H = F(43,58)**3
S = 1/(1+H)
I,J = F(7,50),F(19,50)
SIDES = tuple((1+H)**(-i)*(1+L)**(i-5) for i in range(6))


@dataclass(frozen=True)
class Arm:
    """Every spine vertex uses five fixed children and one continuation."""
    digits: tuple

    def size(self):
        return len(MID)+sum(1+j*len(HIGH)+(5-j)*len(LOW) for j in self.digits)

    def attach(self,g):
        prev = attach(g,MID)
        for j in reversed(self.digits):
            v = len(g)
            g.add_edge(v,prev)
            for i in range(5):
                g.add_edge(v,attach(g,HIGH if i<j else LOW))
            prev = v
        return prev

    def odds(self):
        z = F(1,4)
        for j in reversed(self.digits):
            z = SIDES[j]/(1+z)
        return z


def tune(target,tolerance):
    x = F(target)
    if not I<=x<=J or tolerance<=0:
        raise ValueError("outside the regular tuning interval")
    digits = []
    error = F(1)
    while error>tolerance:
        j,x = next((j,a/x-1) for j,a in enumerate(SIDES) if I<=a/x-1<=J)
        digits.append(j)
        error *= F(4,5)
    return Arm(tuple(digits))


def gain(z,tau):
    """Five identical arms at a degree-seven vertex with a probe and a parent."""
    if not F(1,2)<=z<=1 or not 0<tau<=F(1,8):
        raise ValueError("invalid vacancy threshold")
    target = center(tau/128)/z
    lo,hi = I,J
    assert (1+hi)**-5<target<(1+lo)**-5
    while hi-lo>tau/512:
        mid = (lo+hi)/2
        if (1+mid)**-5<target:
            hi = mid
        else:
            lo = mid
    return tune((lo+hi)/2,tau/512)


@dataclass(frozen=True)
class Probe:
    """A connected punctured graph, already capped except at one vertex."""
    graph: nx.Graph
    root: int


def probe(h,x,y,tilt):
    """Expose x after deleting xy. Fill y at vacancy factor S or R."""
    g = h.copy()
    g.remove_edge(x,y)
    comp = nx.node_connected_component(g,x)
    labels = [x]+[v for v in g if v in comp and v!=x]
    index = {u:i for i,u in enumerate(labels)}
    base = nx.Graph()
    base.add_nodes_from(range(len(labels)))
    base.add_edges_from((index[u],index[v]) for u,v in g.edges if u in comp)
    for u in labels:
        for j in range(7-h.degree(u)):
            base.add_edge(index[u],attach(base,MID))
    if y in comp:
        base.add_edge(index[y],attach(base,HIGH if tilt else MID))
    assert checked(base,6,7) and all(d==7-(v==0) for v,d in base.degree)
    return Probe(base,0)


@dataclass(frozen=True)
class Query:
    source: Probe
    arm: Arm
    levels: int

    def size(self):
        copies = 6**self.levels
        leaves = 1+len(self.source.graph)+5*self.arm.size()
        side = copies*leaves+(copies-1)//5
        return 2*side,7*side

    def contacts(self):
        g = nx.Graph()
        def tree(d):
            v = len(g)
            g.add_node(v)
            if not d:
                u = attach(g,self.source.graph,self.source.root)
                g.add_edge(v,u)
                for _ in range(5):
                    g.add_edge(v,self.arm.attach(g))
            else:
                for _ in range(6):
                    g.add_edge(v,tree(d-1))
            return v
        a,b = tree(self.levels),tree(self.levels)
        edges = ((a,b),*g.edges)
        g.add_edge(a,b)
        assert self.size()==(len(g),len(edges)) and checked(g,7,7)
        return edges

    def program(self,inverted=True):
        return unit_contacts(self.contacts(),inverted=inverted).program


def restore(u):
    """Cap the open terminal after measuring its vacancy."""
    return u/(R+(1-R)*u)


def ratio(p,q,b):
    """Three restored vacancy probabilities, third with changed y cap."""
    t = S/R
    joint = (b*(t+(1-t)*q)-t*p)/(1-t)
    return (p+q-(2-R)*joint)/R


def schedule(tau,confidence_bits,slack):
    depth = 30
    separation = tau/8
    while separation<=F(1,200):
        separation *= F(6,5)**2
        depth += 2
    if slack is None:  # earlier quarter-error comparison
        return depth,F(2,3),1152*confidence_bits
    amp = calibrate(slack)
    extra = ceil(2*confidence_bits/amp.slack**2)
    return depth+amp.extra,(amp.small+amp.large)/2,extra


def estimate(g,relative,failure,query,*,slack=None):
    """Count independent sets of a simple seven-regular graph.

    query(job,trials) returns hits after undoing inversion, as in the
    previous physical adapter. With slack=None it may err by a quarter.
    Otherwise slack bounds limiting tolerance minus the actual error.
    """
    relative,failure = F(relative),F(failure)
    if (g.is_multigraph() or g.is_directed() or nx.number_of_selfloops(g)
            or any(d!=7 for _,d in g.degree) or not 0<relative<1 or not 0<failure<1):
        raise ValueError("need a simple seven-regular graph and valid errors")
    edges = list(g.edges)
    if not edges:
        return F(1)
    tau = relative/(1024*len(edges))
    bound = 3*len(edges)*ceil(1/tau).bit_length()
    depth,cut,trials = schedule(tau,ceil(bound/failure).bit_length(),slack)
    cache = {}
    def price(s):
        lo,hi = F(1,2),F(1)
        while hi-lo>tau:
            z = (lo+hi)/2
            if z not in cache:
                cache[z] = gain(z,tau)
            if query(Query(s,cache[z],depth),trials)>=trials*cut:
                hi = z
            else:
                lo = z
        return restore((lo+hi)/2)
    h = g.copy()
    product = (1+R**7)**len(g)
    for x,y in edges:
        p = price(probe(h,x,y,False))
        q = price(probe(h,y,x,False))
        b = price(probe(h,x,y,True))
        product *= max(F(1,4),min(1/R,ratio(p,q,b)))
        h.remove_edge(x,y)
    return product
