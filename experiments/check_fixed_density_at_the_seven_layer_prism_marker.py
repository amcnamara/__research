"""Integer bounds, calibrated pressure controls and two genuine tilts."""
from decimal import Decimal as Real, ROUND_CEILING, ROUND_FLOOR, localcontext
from fractions import Fraction as F
from itertools import product
from math import prod

import networkx as nx

from check_the_connected_prism_front_at_one_fixed_back_length import fan_decimal
from fixed_density_at_the_seven_layer_prism_marker import (
    Allocation, D, bisect, extend, transfer, tree, rooted_graph,
)
from peeling_the_exterior_at_the_fixed_prism_calibration import (
    P, classify, dense_interval, test_density,
)
from tuning_the_connected_prism_front_at_one_fixed_back_length import (
    advance, calibration, invert,
)
from connected_unit_counts_from_a_prism_edge_with_equal_neighborhoods import counts, marker

L,U = P,F(1618034,1000000)


def tables():
    opened = [[0,0],[0,0]]
    for b in product(range(2),repeat=12):
        if not any(b[i] and b[j] for i in range(6) for j in range(6,12)
                   if (i,j)!=(0,6)):
            opened[b[0]][b[6]] += 1
    assert opened==[[63,32],[32,1]]
    assert D==tuple(map(sum,zip(*opened)))+tuple(opened[0])
    for h in range(21):
        g = extend(nx.empty_graph(1),0,1,0,h)
        assert len(g)==126 and nx.is_tree(g)
        def count(v,u):
            kids = [count(j,v) for j in g[v] if j!=u]
            return prod(a+b for a,b in kids),prod(a for a,b in kids)
        a,b = count(1,0)
        assert tree(h)==(a,b,a,0)
    for k in range(2):
        base = rooted_graph(nx.complete_bipartite_graph(3,3),0,3,k,1,1)
        last = len(base)-6-k-1
        assert base.degree(last)==k+2
        for h in (0,1,19,20,21,40):
            full = extend(base,last,2,3,h)
            assert nx.is_bipartite(full) and nx.is_connected(full)
            assert max(dict(full.degree()).values())==6
            assert full.number_of_edges()-base.number_of_edges()==2*125+3*36
            assert len(full)-len(base)==2*125+3*12
    first = nx.star_graph(5)
    second = nx.path_graph(6)
    def sizes(g):
        sets = [b for b in product(range(2),repeat=6)
                if not any(b[i] and b[j] for i,j in g.edges)]
        return len(sets),sum(1-b[0] for b in sets)
    assert sizes(first)==(33,32) and sizes(second)==(21,13)
    # Independent first check before strengthening to a 125-site tree.
    from tuning_the_connected_prism_front_at_one_fixed_back_length import product as mm
    from fixed_density_at_the_seven_layer_prism_marker import power
    small = mm(power((16,1,16,0),12),power(D,5))
    assert min(sum(small[:2]),sum(small[2:]))>U**120
    print("opened, 120-site free/blocked",opened,sum(small[:2]),sum(small[2:]))


def count_ranges():
    high,low = F(178577,100000),F(1638,1000)
    d,e = F(148914,100000),F(149,100)
    assert L**2<L+1 and U**2>U+1
    for matrix,n,v,lower,upper in [
            (tree(20),125,92769,high,F(1786,1000)),
            (tree(0),125,67669,F(1637,1000),low),
            (D,12,72481,d,e)]:
        x,y,z,w = matrix
        for c,h in [(100000*x+v*y,100000),(100000*z+v*w,v)]:
            assert lower**n<=F(c,h)<=upper**n
    for a in (183,200):
        assert (high**a*d**(400-a))**20>2*U**8000
        assert 2*(low**a*e**(400-a))**20<L**8000
    checked = 0
    for target,r in product((400,417),(3000,1152000)):
        for N in (1,5,32):
            size = Allocation(N,r,target)
            n = size.outside
            assert n>=64000*size.budget
            for s in range(1,N+1):
                for edges,k in product(range(s-1,3*s+1),range(2)):
                    a,b = size.blocks(s,edges,k)
                    assert abs(400*125*a-(600-target)*n)<=800*size.budget
                    assert abs(400*12*b-(target-200)*n)<=800*size.budget
                    assert n==r*(s+1+k)+125*a+12*b
                    checked += 1
    print("size and edge budgets",checked)


def tree_means(t,star):
    # Differentiate a rooted tree partition by conditioning on its root.
    a,b = 1,t
    i,j = 0,1
    for d in ([5] if star else [1]*5)+[5,4]:
        i,j = d*(i*a+j*b)/(a+b),1+d*i
        a,b = (a+b)**d,t*a**d
    return (i*a+j*b)/(a+b),i


def dense_means(t):
    for x,y in product(range(2),repeat=2):
        sizes = [sum(b) for b in product(range(2),repeat=12) if not (
            x*b[0] or y*b[6] or any(b[i] and b[j] for i in range(6)
            for j in range(6,12) if (i,j)!=(0,6)))]
        yield sum(i*t**i for i in sizes)/sum(t**i for i in sizes)


def refusal():
    for label,n,means in [("star",125,lambda t: tree_means(t,True)),
                          ("path",125,lambda t: tree_means(t,False)),
                          ("dense",12,dense_means)]:
        diff = max(means(F(1)))-min(means(F(3,4)))
        assert 250*diff<17*n
        print(label,"conditional mean spread per site",float(diff/n))
    # Connected examples beyond the old degree-pair and pressure tests.
    # One group has 375 tree vertices, 480 dense ones.
    M = transfer(3,40,60)
    assert 32*min(sum(M[:2]),sum(M[2:]))>U**855
    assert 65**(50*36)*127**1515>(2*U**855)**36
    assert (F(7,8)*U)**12<127
    for i,j in product(range(1,7),repeat=2):
        assert (2**i+2**j-1)**36>=127**(i*j)
    assert F(7,4)**5>16 and 4*32768//5>25024
    # Use a scaled instance for actual classification, with a torus
    # (one edge open) attached beyond the high density chain.
    torus = nx.cartesian_product(nx.grid_2d_graph(4,4,periodic=True),nx.complete_graph(3))
    torus = nx.convert_node_labels_to_integers(torus)
    i,j = next(iter(torus.edges))
    torus.remove_edge(i,j)
    base,_ = marker(1,1)
    count = 8
    for _ in range(count):
        v = len(base)
        base = extend(base,4 if v==6 else v-6,3,40,60)
    n = len(base)
    graph = nx.union(base,nx.relabel_nodes(torus,lambda x:n+x))
    graph.add_edge(n-6,n+i)
    back = calibration(len(graph),1)
    shores = [(graph,frozenset((0,1)),1),(back,frozenset((0,1)),1)]
    outside,li,_,_ = classify(shores,1,2)
    assert li==len(graph) and len(outside)==count*855+len(torus) and test_density(outside)
    lo,hi = dense_interval(shores,1,2)
    assert hi-lo<F(499,1000)
    print("calibration control",len(outside),outside.number_of_edges(),li,float(hi-lo))


def check_tilts():
    """Unrestricted answers inside a factor-65536 band on integer parameters."""
    total = 0
    for s,z,w in [(1,2,1),(6,15,11)]:
        for r in [30,240]:
            estimates = []
            for k in (0,1):
                # A reduced marker gives small integer tests, with the
                # same two tilts and the genuine transfer at the far end.
                x = z<<k
                start = advance((counts(1,1)[0]*x,counts(1,1,True)[0]*w),r-1,(x,w))
                a,b = 24,250
                def full(h):
                    u,v,l,t = transfer(a,b,h)
                    return start[0]*(u+v)+start[1]*(l+t)
                back = full(10*a)
                assert full(0)<<16<back and full(20*a)>back<<16
                row = []
                for policy in (lambda _: False,lambda _: True,lambda j: bool(j%2)):
                    def answer(h):
                        d = full(h)
                        if d>=back<<16:
                            return True
                        return False if back>=d<<16 else policy(h)
                    h,estimate = bisect(a,b,back,answer)
                    assert answer(h) and not answer(h-1)
                    assert estimate<<18>sum(start) and estimate<sum(start)<<19
                    row.append(estimate)
                    total += 1
                estimates.append(row)
            for plain,leaf in product(*estimates):
                _,zhat = invert(s,r,plain,leaf,d=1,leaves=1)
                assert (zhat+F(1,r))**r*2**8192>=z**r
                assert zhat**r<=z**r*2**8192
    print("hostile bisections",total)


def endpoint(z,w,size,k,a,b,h,odd,rounding):
    with localcontext() as c:
        c.prec,c.rounding,c.Emax,c.Emin = 80,rounding,10**16,-10**16
        x,y = Real(z<<k),Real(w)
        free,taken = (fan_decimal(8,p,odd) for p in (False,True))
        l,m = advance((free*x,taken*y),size.copies-1,(x,y))
        s,t,u,v = transfer(a,b,h,cast=Real)
        front = l*(s+t)+m*(u+v)
        back = sum(advance(tuple(fan_decimal(7,p,odd) for p in (False,True)),
                           size.order-1,(Real(1),Real(1))))
        return front,back


def large():
    for target,k in product((400,417),range(2)):
        # K_3,3 with a marked root and all copies for epsilon one half.
        size = Allocation(6,1152000,target)
        a,b = size.blocks(6,9,k)
        def prices(h,odd=False):
            return [endpoint(15,11,size,k,a,b,h,odd,r)
                    for r in (ROUND_FLOOR,ROUND_CEILING)]
        def side(h):
            (l,x),(u,y) = prices(h)
            assert l<=u and x<=y
            if l>y:
                return True
            assert u<x
            return False
        low,high = 0,20*a
        while high-low>1:
            mid = (low+high)//2
            if side(mid):
                high = mid
            else:
                low = mid
        assert not side(low) and side(high)
        def rate(h):
            (l,x),(u,y) = prices(h)
            (l1,x1),(u1,y1) = prices(h,True)
            with localcontext() as c:
                c.prec,c.Emax,c.Emin = 64,10**16,-10**16
                c.rounding = ROUND_CEILING
                highden = u+y
                highnum = u1+y1
                c.rounding = ROUND_FLOOR
                lowden = l+x
                lo = int((l1+x1)*10**9/highden)
                c.rounding = ROUND_CEILING
                hi = int(highnum*10**9/lowden)
                assert lo==hi
                return lo
        values = [rate(h) for h in (0,low,high,20*a)]
        assert values[-1]-values[0]>500100000
        print("target,j,k,a,b,first high,XOR billionths",target,size.order,k,a,b,high,values)


if __name__=="__main__":
    tables()
    count_ranges()
    refusal()
    check_tilts()
    large()
