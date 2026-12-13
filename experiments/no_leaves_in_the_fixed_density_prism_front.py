"""Fix j=n, mean four and minimum degree two in the same seven-layer reduction."""
from dataclasses import dataclass
from fractions import Fraction as F
from functools import partial
from math import ceil, prod
import networkx as nx

from fixed_density_at_the_seven_layer_prism_marker import (
    BACK, FRONT, MID, SLACK, FixedFile, D, calibration, fan, extend,
    invert, product, power, rooted_graph, two_layers, attached,
)
from tuning_the_connected_prism_front_at_one_fixed_back_length import advance

HIGH = (35,33,33,32)
LOW = (28,26,26,24)
END = (5,2,5,0)


def chain(a,b,h):
    if not 0<=h<=a or b<0:
        raise ValueError("invalid step")
    return product(product(power(HIGH,h),power(LOW,a-h)),power(D,b))


def cells(base,last,a,b,h):
    if not 0<=h<=a or b<1 or last not in base or base.degree(last)>5:
        raise ValueError("need a spare incidence and positive dense length")
    x = base.copy()
    for i in range(a):
        u = len(x)
        x.add_edge(last,u)
        x.add_edges_from((u+j,u+k) for j in range(2) for k in range(2,8)
                         if (j,k)!=(0,2))
        if i>=h:
            x.remove_edges_from([(u,u+6),(u+1,u+7)])
            x.add_edges_from([(u,u+1),(u+6,u+7)])
        last = u+2
    return extend(x,last,0,b,0)


def triangles(base,r,s,n):
    """Add two adjacent neighbors on a fresh triangle to each path site."""
    for i in range(r):
        v = n+(s+1)*i
        y = len(base)
        nx.add_cycle(base,range(y,y+3))
        base.add_edges_from([(v,y),(v,y+1)])


def core_pair(g,root,r,k,attachment=partial(fan,8)):
    """The same numbered path carries the extra triangles at both tilts."""
    base = rooted_graph(g,root,r,0,attachment=attachment)
    stride = len(g)+1
    n = len(base)-r*stride
    x = [n+stride*i for i in range(r)]
    prev, = [v for v in base[x[0]] if v<n]
    base.remove_edge(prev,x[0])
    collar = len(base)
    nx.add_cycle(base,range(collar,collar+4))
    base.add_edges_from([(prev,collar),(collar,x[0])])
    last = x[-1]
    y = []
    for _ in range(r):
        u = len(base)
        y.append(u)
        base.add_edges_from([(last,u),(u,u+1)])
        nx.add_cycle(base,range(u+1,u+4))
        last = u
    if k:
        triangles(base,r,len(g),x[0])
        names = dict(zip(x+y,y+x,strict=True))
        numbered = nx.empty_graph(len(base))
        numbered.add_edges_from((names.get(i,i),names.get(j,j)) for i,j in base.edges)
        return numbered,names[last]
    triangles(base,r,3,y[0])
    return base,last


def dummy(r,k):
    x,y = 4*4**(1-k),3*2**(1-k)
    return sum(advance((x,y),r-1,(x,y)))


@dataclass(frozen=True)
class Schedule:
    population: int
    copies: int

    def __post_init__(self):
        if self.population<=0 or self.copies<=0 or self.copies%36:
            raise ValueError("positive order and multiple of 36 required")

    @property
    def budget(self):
        return BACK+FRONT+self.copies*(self.population+8)

    @property
    def outside(self):
        return 32+36*((64000*self.budget+3)//36)

    @property
    def order(self):
        return FRONT+self.outside

    def blocks(self,s,e,k):
        if not (1<=s<=self.population and s<=e<=3*s and k in (0,1)):
            raise ValueError("incorrect size, edge count or tilt")
        u,v = self.copies*(s+8),self.copies*(e+12)
        a,rem = divmod(self.outside-8+v-3*u,12)
        assert rem==0
        b,rem = divmod(4-v+2*u+4*a,12)
        assert rem==0 and a>0 and b>0
        assert u+8*a+12*b+4==self.outside
        assert v-1+12*a+36*b+5==2*self.outside
        return a,b

    def packet(self,g,root,k,h):
        a,b = self.blocks(len(g),g.number_of_edges(),k)
        core,last = core_pair(g,root,self.copies,k)
        front = cells(core,last,a,b,h)
        assert len(front)==self.order
        assert front.number_of_edges()==FRONT+2*self.outside
        outside = front.subgraph(range(FRONT,len(front)))
        assert all(2<=d<=6 for _,d in outside.degree())
        back = calibration(self.order,attachment=partial(fan,7))
        cap = self.order+BACK
        return two_layers(front,back,services=3*cap,sources=7*cap)


def boundary(a,b,back,answer,normalizer):
    lo,hi = 0,a
    while hi-lo>1:
        mid = (lo+hi)//2
        if answer(mid):
            hi = mid
        else:
            lo = mid
    x,y,_,_ = chain(a,b,hi)
    scale = normalizer*(x+y)
    return hi,(back+scale-1)//scale


class NoLeavesFile(FixedFile):
    def read(self,g,root,failure,sampler,rng,decorated):
        r = self.size.copies
        def estimate(k):
            a,b = self.size.blocks(len(g),g.number_of_edges(),k)
            trials = ceil(2*(ceil(2*a.bit_length()/failure).bit_length()+1)/SLACK**2)
            def answer(h):
                data = self.receive(self.size.packet(g,root,k,h),decorated,rng)
                total = 0
                for _ in range(trials):
                    x,y = sampler(*data)
                    total += x^y
                return F(total,trials)>MID
            return boundary(a,b,self.back,answer,7*dummy(r,k))[1]
        return invert(len(g),r,estimate(0),F(estimate(1),1<<r),
                      evaluate=partial(attached,8))[1]


def regular_split(graph,estimate):
    """One inclusion-exclusion at an edge in each connected regular graph."""
    if (graph.is_directed() or graph.is_multigraph() or nx.number_of_selfloops(graph)
            or any(d!=6 for _,d in graph.degree())):
        raise ValueError("simple six-regular inputs required")
    def call(g):
        v = next(v for v in g if 2<=g.degree(v)<=5)
        return estimate(g,v)
    def component(A):
        x,y = next(iter(graph.subgraph(A).edges))
        def deleted(cut):
            induced = graph.subgraph(A-set(cut))
            return prod(call(induced.subgraph(c)) for c in nx.connected_components(induced))
        # Truncate on the small probability of a failed count estimate.
        return max(1,deleted([x])+deleted([y])-deleted([x,y]))
    return prod(component(A) for A in nx.connected_components(graph))


def count_regular(graph,eps,failure,sampler,rng,*,decorated=False):
    eps,failure = F(eps),F(failure)
    if not (0<eps<1 and 0<failure<1):
        raise ValueError("invalid tolerance")
    n = max(len(graph),1)
    data = NoLeavesFile(Schedule(n,36*ceil(10000*n/eps)))
    return regular_split(graph,lambda g,u:data.read(g,u,failure/(3*n),sampler,rng,decorated))
