"""Exact-depth table for weighted marked rotations at global positive degree at most six."""

from fractions import Fraction as F
from itertools import product

from check_two_route_marker_odds_without_counting_prism_completions import flags
from eight_layers_of_weighted_flags_at_the_two_route_prism_marker import active_graph
from rotations_of_two_routed_colors_at_ranked_prism_joins import RotationFactors,RoutedLatin
from two_route_marker_odds_without_counting_prism_completions import (
    MarkerBounds,marker_bounds,
)


# (smaller activity when the other is one, degree outside at the first, at the second).
# For equal activities use ascending degrees. Unlisted patterns require no neighbor data.
RADIUS = {
    (F(1,4),4,5):1, (F(1,4),5,5):1,
    (F(1,2),3,5):1, (F(1,2),4,4):1, (F(1,2),4,5):2,
    (F(1,2),5,4):1, (F(1,2),5,5):2,
    (1,3,4):1, (1,3,5):2, (1,4,4):2, (1,4,5):4, (1,5,5):8,
}


def ordered(w,graph,ports):
    u,v = sorted(ports,key=lambda i:(w[i],len(graph[i])))
    d,e = len(graph[u])-1,len(graph[v])-1
    return u,v,d,e,RADIUS.get((w[u],d,e),0) if w[v]==1 else 0


def exact_interval(w,graph,v,deleted,depth,degree):
    if not depth:
        return w[v]/(1<<degree),w[v]
    a = b = w[v]
    removed = deleted|{v}
    for u in sorted(graph[v]-deleted):
        lo,hi = exact_interval(w,graph,u,removed,depth-1,5)
        a /= 1+hi
        b /= 1+lo
        removed.add(u)
    return a,b


def first_certified(triples,marker):
    """For a positive 00 use only the weighted ball and the marked degrees after parsing."""
    f = RotationFactors(triples,marker)
    w,g = active_graph(f)
    if any(len(row)>6 for row in g.values()):
        raise ValueError("outside the global six-degree promise")
    ids,table = f.tables[f.at]
    if (len(set(ids))!=2 or not all(w[v] for v in ids)
        or not any(marker in r for r in table[(0,0)])):
        return None,marker_bounds(triples,marker)
    u,v,d,e,h = ordered(w,g,ids)
    a,b = exact_interval(w,g,u,{v},h,d)
    c,z = exact_interval(w,g,v,{u},h,e)
    local = 1/(1+b+z),1/(1+a+c)
    outer = 1/(1+w[u]+w[v]),1/(1+w[u]/(1<<d)+w[v]/(1<<e))
    if local[1]-local[0]>=F(4991,10000):
        raise ArithmeticError("sharp upper certificate failed")
    return h,MarkerBounds("00",(w[u],w[v]),(d,e),outer,local,len(f.blocks))


def received_coin(received):
    h,result = first_certified(received.triples,received.marker)
    c = result.coin(received)
    if c.error>=F(1,4):
        raise ArithmeticError("uncertified output")
    return h,c


# The following outward rational estimates certify the table without generating a full fan.
def rounded(v,up):
    D = 10**24
    return F((D*v.numerator+(v.denominator-1 if up else 0))//v.denominator,D)


def enclosure(d,e,x,h):
    # h=0 allows no knowledge of neighbors except their counts. Set every neighbor
    # effectively vacant for the limiting high odds, or a free unit for the low odds.
    l = [F(0)]*2
    u = [F(1)]*2
    for i in range(h):
        l,u = ([rounded((1+u[1-side])**-5,side) for side in (0,1)],
               [rounded((1+l[1-side])**-5,side) for side in (0,1)])
    def base(k):
        return [(1+t)**-k for t in reversed(u)],[(1+t)**-k for t in reversed(l)]
    (a,b),(c,z) = base(d),base(e)
    low = [x*t+w for t,w in zip(a,c)]
    high = [x*t+w for t,w in zip(b,z)]
    widths = [1/(1+low[1-side])-1/(1+high[side]) for side in (0,1)]
    if h:
        # Both required exponents lie between the child r and one.
        r = l[1]*(1+u[0])/(u[0]*(1+l[1]))
        lower = ((1+high[0])/(1+low[1]))**2
        upper = ((1+high[1])/(1+low[0]))**2
        for A,B in ((a,b),(c,z)):
            assert r<=lower*A[0]/B[1] and upper*A[1]<=B[0]
    return widths


def certify():
    table = {}
    for x,d,e in product((F(1),F(1,2),F(1,4),F(1,8)), range(6), range(6)):
        if x==1 and d>e:
            continue
        h = RADIUS.get((x,d,e),0)
        lo,hi = enclosure(d,e,x,h)
        assert hi<F(4991,10000)
        if h:
            # At radius zero use small positive activities on the external neighbors,
            # keeping all marked degrees. No unseen vertex has to be forced.
            miss,_ = enclosure(d,e,x,h-1)
            if h==1:
                maximum = x/(1+F(1,2**20))**d+1/(1+F(1,2**20))**e
                miss = 1/(1+x/2**d+F(1,2**e))-1/(1+maximum)
            assert miss>F(5001,10000)
            table[x,d,e]=h
            print(x,d,e,h,int(10**9*miss),int(10**9*lo),int(10**9*hi))
    assert table==RADIUS
    # Every sum at most one is covered by 1/32 per unit of marked activity.
    assert F(32,33)-F(1,2)<F(4991,10000)
    assert F(256,265)-F(8,17)<F(4991,10000)
    assert F(4991,20000)+F(2,1<<24)<F(1,4)
    assert F(5001,10000)-F(2,1<<24)>F(1,2)


def flag_controls():
    # Invoke every positive-depth branch on a signed-service forest at its
    # proper marked degree. Full sharpness at depth eight uses the recurrences.
    total = 0
    for (x,d,e),depth in RADIUS.items():
        def program(high):
            edges = [(0,1)] + [(int(j>=d),j+2) for j in range(d+e)]
            unary = [(0,)]*(x.denominator.bit_length()-1)
            if depth==1:
                unary.extend((j+2,) for j in range(d+e) for _ in range(0 if high else 20))
            elif high:
                leaf = 2+d+e
                for v in range(2,2+d+e):
                    for _ in range(5):
                        edges.append((v,leaf))
                        leaf+=1
            return edges*2+unary
        tests = [program(branch) for branch in (False,True)]
        size = max(map(len,tests))
        values = []
        for cells in tests:
            cells.extend([()]*(size-len(cells)))
            tr = flags(cells)
            h,cert = first_certified(tr,0)
            assert h==depth
            a,b = RoutedLatin(tr,0).counts()
            p = F(b,a+b)
            assert cert.refined[0]<=p<=cert.refined[1]
            values.append(p)
            total+=1
        if depth<=2:
            assert abs(values[1]-values[0])>F(5001,10000)
    print("flag controls",total)


if __name__=="__main__":
    certify()
    flag_controls()
