"""Two interchangeable lanes around a cylinder. Inspect marked balls through the contact."""

from itertools import product
from collections import Counter
from fractions import Fraction as F

import networkx as nx

from check_calibrated_seven_layer_prism_weights import anchored,crossing,integers
from seven_or_eight_matched_layers_at_a_prism_edge import fan_counts


def cylinder(length,width,twist,tail=0):
    """Lane gadgets are K_5,5, with one positive and one negative terminal per bond.
    A terminal is never used twice. Reserve port 4 at the root by using an open edge row.
    """
    assert length>=4 and width>=1
    g=nx.Graph()
    def x(i,j,b,s,t):
        return (i,j,b,s,t)
    for i,j,b in product(range(length),range(width),range(2)):
        for u,v in product(range(5),repeat=2):
            g.add_edge(x(i,j,b,0,u),x(i,j,b,1,v))
        for s in range(2):
            if b==0:
                g.add_edge(x(i,j,0,s,0),x(i,j,1,s,0))
            r=b^int(twist and i+1==length)
            g.add_edge(x(i,j,b,s,1),x((i+1)%length,j,r,1-s,2))
            if j+1<width:
                g.add_edge(x(i,j,b,s,3),x(i,j+1,b,1-s,4))
    root=x(0,0,0,0,4)
    last=root
    for a in range(tail):
        g.add_edge(last,a)
        last=a
    assert nx.is_connected(g) and max(dict(g.degree).values())==6
    assert g.degree(root)==5+bool(tail)
    return g,root


def all_balls(length,width,radius,tail):
    """Explicit image of every center and every induced edge, preserving root and exterior."""
    assert 2*radius+1<length
    g,root=cylinder(length,width,False,tail)
    h,_=cylinder(length,width,True,tail)
    centers=set()
    for center in g:
        i=center[0] if isinstance(center,tuple) else 0
        # Columns in the interval are lifted to integers. Floor division counts seam crossings.
        shifts={t%length:(t//length)&1 for t in range(i-radius,i+radius+1)}
        offset=shifts.get(0,0)
        def lift(v):
            if not isinstance(v,tuple):
                return v
            a,j,b,s,t=v
            return (a,j,b^shifts[a]^offset,s,t)
        other=lift(center)
        centers.add(other)
        first=nx.single_source_shortest_path_length(g,center,cutoff=radius)
        second=nx.single_source_shortest_path_length(h,other,cutoff=radius)
        assert {lift(v):d for v,d in first.items()}==second
        if root in first:
            assert lift(root)==root
        for u in first:
            assert {lift(v) for v in g[u] if v in first}==set(h[lift(u)]).intersection(second)
    assert centers==set(h)
    return len(g)


def tables(forced=False):
    """A K5,5 lives on one side, counting the empty configuration exactly once."""
    local=Counter()
    for sign in (1,-1):
        for mask in range(int(sign<0),32):
            if forced and sign==1 and mask&16:
                continue
            local[tuple(sign*((mask>>i)&1) for i in range(3))]+=1
    assert sum(local.values())==63-16*forced
    return local


PAIRS=list(product((-1,0,1),repeat=2))


def matrix(forced=False):
    """State = signs at the two outgoing terminal pairs of the last column."""
    a=[[0]*len(PAIRS) for _ in PAIRS]
    for ((x,r,l),c),((y,w,v),d) in product(tables(forced).items(),tables().items()):
        if x==y and x:
            continue
        for i,(o,p) in enumerate(PAIRS):
            if o*l!=-1 and p*v!=-1:
                a[i][PAIRS.index((r,w))]+=c*d
    return a


def compose(A,B):
    return [[sum(x*y for x,y in zip(row,col)) for col in zip(*B)] for row in A]


def traces(length):
    def both(M):
        return tuple(sum(row[PAIRS.index((x,y) if t==0 else (y,x))]
                         for row,(x,y) in zip(M,PAIRS)) for t in (0,1))
    one=matrix()
    T=one
    X=matrix(True)
    for _ in range(length-1):
        X=compose(X,one)
        T=compose(T,one)
    return list(zip(both(T),both(X)))


def odd_mass(r,z,w,h):
    a=fan_counts(h,False)[1]*z
    b=fan_counts(h,True)[1]*w
    for _ in range(1,r):
        a,b=(a+b)*z,a*w
    return a+b


def odd_back(j):
    def fib(s):
        if s==0:
            return 0,1
        x,y=fib(s//2)
        u,v=x*(2*y-x),x*x+y*y
        return (v,u+v) if s&1 else (u,v)
    a,b=fib(j)
    return a*fan_counts(7,True)[1]+b*fan_counts(7,False)[1]


def finite():
    total=0
    for length in (4,6,10,16):
        for width in (1,2,3):
            total+=all_balls(length,width,length//2-1,length+4)
    print("all paired rooted balls",total)
    r=16384
    (z,w),(a,b)=traces(4)
    assert (z,w,a,b)==(47035809195521,34993870419857,46961639204353,34938437107601)
    assert min(F(z,a),F(w,b))**r>2**36
    high,low=anchored(r,z,w),anchored(r,a,b)
    j=crossing(low<<16)
    back=integers(j)
    assert low<<16<=back<=high>>16
    assert 0<j<2*(976562+81*r)
    print("two closure counts",z,w,a,b)
    rates=[10**10*(odd_mass(r,x,y,8)+odd_back(j))//(s+back)
           for x,y,s in ((z,w,high),(a,b,low))]
    assert rates[0]-rates[1]>5001000000
    print("ground XOR rates rounded down in units of 1e-10",rates)
    print("index, bit lengths",j,low.bit_length(),back.bit_length(),high.bit_length())


if __name__=="__main__":
    finite()
