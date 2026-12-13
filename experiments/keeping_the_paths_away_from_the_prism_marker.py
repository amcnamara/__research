"""Common eight-layer interval away from all contacts, and the test at equality."""
from fractions import Fraction as F

import networkx as nx

from a_passive_star_at_a_six_contact_prism_marker import signed
from one_open_triangle_at_the_degree_six_prism_marker import (
    Comparison,CycleContacts,estimate as earlier)
from pricing_open_implication_paths_at_a_numbered_prism_marker import PathGeometry,members
from seven_or_eight_matched_layers_at_a_prism_edge import edge_interval
from two_closed_orbits_beside_four_prism_contacts import ClosedMarker


def local_interval(adj,ports,contacts):
    """Stop before a single path or suffix assignment has been enumerated."""
    if (len(ports)!=2 or ports[0]==ports[1] or ports[1] not in adj[ports[0]]
            or any(len(row)>6 for row in adj.values())):
        raise ValueError("need marked edge and closed degree at most six")
    seen=last=frozenset(ports)
    for _ in range(8):
        last=frozenset(u for v in last for u in adj[v])-seen
        seen=seen|last
    if not seen.isdisjoint(contacts):
        raise ValueError("a surviving contact lies within eight steps")
    lo,hi=edge_interval(adj,frozenset(ports),8)
    assert hi-lo<=F(5885952,11803207)
    return lo,hi


class FarContacts(ClosedMarker):
    """Permit any number of exceptional triangles. Read marked membership."""
    def __init__(self,triples,marker):
        PathGeometry.__init__(self,triples,marker)
        flag,kind=self.data.mark
        if (flag not in self.fixed or kind==2
                or any(v not in self.owner for v in self.data.require[flag])):
            raise ValueError("expected two closed targets of a fixed flag")
        self.ports=tuple(self.owner[v] for v in self.data.require[flag])
        if any(self.disabled>>v&1 for v in self.ports):
            raise ValueError("disabled target")
        self.contacts=frozenset(i for _,i in self.delete if not self.disabled>>i&1)
        adj={i:set(members(row)) for i,row in enumerate(self.adj) if not self.disabled>>i&1}
        lo,hi=local_interval(adj,self.ports,self.contacts)
        self.interval=(lo,hi) if kind==0 else (1-hi,1-lo)


def draw_numbered(clauses,pins,observations,tap,rng,*,weight=None):
    from packed_numbered_prism_three_cycle_inputs import PackedReader
    from receiving_colored_prism_joins_from_numbered_measurements import ReceivedJoin
    model=ReceivedJoin(PackedReader(clauses),pins,observations,tap,weight=weight)
    return FarContacts(model.triples,model.marker).coin(model).draw(rng)


def ring(g,touched,tails):
    """Each tail of length t contributes exactly t+1 positions when active.

    Use g with the marked edge (0,1). Keep that edge at the first ordinary
    triangle, so its mark and sign use the old passive-star reader unchanged.
    """
    if not touched or not tails or min(tails)<1 or not g.has_edge(0,1):
        raise ValueError("need nonempty contacts, positive tails and the marked edge")
    sigma=[None]*3
    def meet(left,right):
        j=len(sigma)
        sigma.extend((j,None,None))
        left.append(j+1)
        right.append(j+2)
    orbit={v:[] for v in g}
    meet(orbit[0],orbit[1])
    x=[]
    for v in touched:
        meet(x,orbit[v])
    for u,v in g.edges():
        if {u,v}!={0,1}:
            meet(orbit[u],orbit[v])

    def follow(i,j):
        assert i//3!=j//3
        sigma[i]=j//3*3+3-j%3
    for line in orbit.values():
        if len(line)<2:
            raise ValueError("need at least two positions per orbit")
        for a,b in zip(line,line[1:]+line[:1]):
            follow(a,b)

    first=len(sigma)
    sigma.extend([None]*(3*(len(tails)-1)))
    labels=[0]+list(range(first,len(sigma),3))
    for i,j,t in zip(labels,labels[1:]+[0],tails,strict=True):
        y,w=[],[]
        meet(y,y)
        right=y.pop()
        for _ in range(t):
            meet(y,w)
        y.append(right)
        for src,row,target in ((i,x if i==0 else [],j+1),(i+1,y,i),(i+2,w,i+2)):
            for a,b in zip([src]+row,row):
                follow(a,b)
            sigma[row[-1] if row else src]=target
    return CycleContacts.triangle_system(sigma)


def layers(depth,arity=5):
    if depth<1 or not 1<=arity<=5:
        raise ValueError("need a positive height and one to five children")
    h=nx.Graph([(0,1)])
    frontier=[0,1]
    for _ in range(depth):
        new=[]
        for v in frontier:
            for _ in range(arity):
                new.append(len(h))
                h.add_edge(v,new[-1])
        frontier=new
    return h,frontier


def system(g,v,tails,*,depth=8,arity=5,copies=40):
    if (g.is_directed() or g.is_multigraph() or nx.number_of_selfloops(g)
            or v not in g or not nx.is_connected(g)
            or any(not 2<=d<=6 for _,d in g.degree) or copies<0):
        raise ValueError("need a connected simple signal of degree two through six")
    h,touched=layers(depth,arity)
    for _ in range(copies):
        ids={w:j for j,w in enumerate(g,len(h))}
        touched.append(ids[v])
        h.add_edges_from((ids[a],ids[b]) for a,b in g.edges())
    return ring(h,touched,tails)


def sectors(depth=8,arity=5):
    """(root vacant, root occupied), before and after removing the last layer."""
    a=b=1
    for _ in range(depth):
        c,d=a,b
        a,b=(a+b)**arity,a**arity
    return (a,b),(c,d)


EXP=654117
CUT=F(352427,10**6)
SAFETY=F(78,10**6)
BATCHES=4110


class Fan(Comparison):
    """repeats counts signal copies. tail counts free suffix bits.

    The single exceptional triangle requires a path of exponential
    length in tail. Its materialization is mathematical at full scale.
    """
    serial=False

    def triangles(self):
        blocks=3*self.tail if self.serial else 1+(1<<self.tail)
        return blocks+(5**9-1)//2-1+2*5**8+self.repeats*(1+self.size()[1])

    def program(self,inverted):
        tails=[1]*self.tail if self.serial else [(1<<self.tail)-1]
        h=system(*self.signal(),tails,copies=self.repeats)
        assert h.n==3*self.triangles()
        return signed(h,inverted).program


class ShortPaths(Fan):
    serial=True


def estimate(g,eps,delta,ask,*,serial=False):
    """The XOR is larger when q is larger. Reverse the comparator output."""
    def compare(plan,trials):
        job=(ShortPaths if serial else Fan)(plan.base,40,EXP)
        n=trials*BATCHES
        hits=ask(job,n)
        if not 0<=hits<=n:
            raise ValueError("invalid hit count")
        return trials if hits*CUT.denominator<CUT.numerator*n else 0
    return earlier(g,eps,delta,compare,error=F(1,4))
