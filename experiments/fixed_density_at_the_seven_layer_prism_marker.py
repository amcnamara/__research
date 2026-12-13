"""Fixed j=n and fixed mean exterior degree (4 or 417/100).

The constructive input to the comparison oracle consists solely of the
two-shore signed physical instance. No efficiency hypothesis on counting
is assumed inside the count inversion.
"""
from dataclasses import dataclass
from fractions import Fraction as F
from functools import partial
from math import ceil,prod

from tuning_the_connected_prism_front_at_one_fixed_back_length import (
    FRONT, BACK, MID, SLACK, FixedFile, attached, count_general, fan, invert,
    calibration, product, rooted_graph, two_layers,
)


def join(weights):
    """Counts at the tree root, when each child pair is (vacant, occupied)."""
    return prod(a+b for a,b in weights),prod(a for a,b in weights)


def tree(h):
    """5-leaf stars at the first h bottom sites and paths on the remaining sites."""
    if not 0<=h<=20:
        raise ValueError("a tree has twenty switches")
    rows = [(32,1)]*h+[(13,8)]*(20-h)
    a,b = join([join(rows[i:i+5]) for i in range(0,20,5)])
    return a,b,a,0


I = (1,0,0,1)
D = (95,33,63,32)


def power(matrix,n):
    assert n>=0
    value = I
    while n:
        if n&1:
            value = product(value,matrix)
        n >>= 1
        if n:
            matrix = product(matrix,matrix)
    return value


def transfer(a,b,h,*,cast=int):
    """Nonnegative row transfer. Decimal checks may round all factors outward."""
    if min(a,b,h)<0 or h>20*a:
        raise ValueError("invalid chain")
    def matrix(values):
        return tuple(map(cast,values))
    used,j = divmod(h,20)
    T = power(matrix(tree(20)),used)
    if j:
        T = product(T,matrix(tree(j)))
    T = product(T,power(matrix(tree(0)),a-used-int(j>0)))
    return product(T,power(matrix(D),b))


def extend(base,end,a,b,h):
    """One incoming bridge per block. Dense exits are opposite the entries."""
    if (min(a,b,h)<0 or h>20*a or end not in base or base.degree(end)>5
            or set(base)!=set(range(len(base)))):
        raise ValueError("invalid chain or incoming contact")
    g = base.copy()
    for _ in range(a):
        top = len(g)
        g.add_edge(end,top)
        end = top
        for _ in range(4):
            parent = len(g)
            g.add_edge(top,parent)
            for _ in range(5):
                root = len(g)
                g.add_edge(parent,root)
                for i in range(5):
                    g.add_edge(root if h else root+i,root+i+1)
                if h:
                    h -= 1
    for _ in range(b):
        start = len(g)
        g.add_edge(end,start)
        g.add_edges_from((start+i,start+j) for i in range(6) for j in range(6,12)
                         if (i,j)!=(0,6))
        end = start+6
    return g


@dataclass(frozen=True)
class Allocation:
    population: int
    copies: int
    target: int = 417  # hundredths of the average degree

    def __post_init__(self):
        if (self.population<1 or self.copies<=0 or self.copies%3000
                or self.target not in (400,417)):
            raise ValueError("positive population, multiple of 3000 copies, target 400 or 417")

    @property
    def budget(self):
        return FRONT+BACK+self.copies*(self.population+2)

    @property
    def outside(self):
        base,step = (1751,3000) if self.target==400 else (369400,600000)
        return base+step*((64000*self.budget-base+step-1)//step)

    @property
    def order(self):
        return FRONT+self.outside

    def blocks(self,s,e,k):
        if not (1<=s<=self.population and 0<=e<=3*s and k in (0,1)):
            raise ValueError("component or tilt not in range")
        n,r = self.outside,self.copies
        m,u = r*(s+1+k),r*(e+2+k)-1
        goal,rem = divmod(n*self.target,200)
        assert not rem
        b,rem = divmod(goal-u-n+m,24)
        assert not rem
        a,rem = divmod(n-m-12*b,125)
        assert not rem and a>0 and b>0 and u+125*a+36*b==goal
        return a,b

    def packet(self,graph,root,extra,h):
        core = rooted_graph(graph,root,self.copies,extra,attachment=partial(fan,8))
        last = len(core)-len(graph)-extra-1
        a,b = self.blocks(len(graph),graph.number_of_edges(),extra)
        front = extend(core,last,a,b,h)
        assert len(front)==self.order
        assert 200*(front.number_of_edges()-FRONT)==self.target*self.outside
        back = calibration(self.order,attachment=partial(fan,7))
        upper = self.order+BACK
        return two_layers(front,back,services=3*upper,sources=7*upper)


def bisect(a,b,back,answer):
    """Answer need only be correct outside the factor 2^16 band."""
    if min(a,b,back)<=0:
        raise ValueError("positive counts required")
    low,high = 0,20*a
    while high-low>1:
        mid = (low+high)//2
        if answer(mid):
            high = mid
        else:
            low = mid
    x,y,_,_ = transfer(a,b,high)
    return high,(back+x+y-1)//(x+y)


class DensityFile(FixedFile):
    def estimate(self,graph,root,eps,failure,sampler,rng,*,decorated):
        r = self.size.copies
        if r<ceil(F(12000)/eps):
            raise ValueError("insufficient copies")
        def read(k):
            a,b = self.size.blocks(len(graph),graph.number_of_edges(),k)
            budget = (20*a).bit_length()
            trials = ceil(2*(ceil(2*budget/failure).bit_length()+1)/SLACK**2)
            def answer(h):
                data = self.receive(self.size.packet(graph,root,k,h),decorated,rng)
                hits = 0
                for _ in range(trials):
                    x,y = sampler(*data)
                    hits += x^y
                return F(hits,trials)>MID
            return bisect(a,b,self.back,answer)[1]
        return invert(len(graph),r,read(0),read(1),evaluate=partial(attached,8))[1]


def count_fixed_density(graph,eps,failure,sampler,rng,*,target=417,decorated=False):
    eps,failure = F(eps),F(failure)
    if not (0<eps<1 and 0<failure<1):
        raise ValueError("invalid tolerance")
    n = max(1,len(graph))
    schedule = Allocation(n,3000*ceil(32*n/eps),target)
    return count_general(graph,eps,failure,sampler,rng,decorated=decorated,
                         root_estimator=DensityFile(schedule).estimate)
