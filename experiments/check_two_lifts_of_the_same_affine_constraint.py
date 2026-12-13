"""Smaller caps run through actual support enumeration. Test both endpoint types."""
from fractions import Fraction
from itertools import product
from random import Random

from one_decisive_count_from_independent_demand_intervals import one
from shared_integer_from_numbered_cubic_tables import Space
from two_bounded_counts_from_a_missing_planar_lattice_point import (
    decisive,filtered,hits,
)


def reduced():
    # Four excesses in [0,1]. Full subset within each three-site group.
    ids = tuple(range(12))
    pools = tuple((tuple((i,1) for i in ids[j::4]),1) for j in range(4))
    c = (1,1,4,6)
    row = {():-3-sum(c),**{(i,):c[i%4] for i in ids}}
    fields = {}
    for q in (3,5):
        space = Space(q)
        space.add(row)
        fields[q] = space.on(ids)
    assert one(fields,ids,pools,arbitrary=True) is None
    def options(tables,length,names,w):
        assert length>=220*len(ids) and names==ids
        assert all(w[i]==w[i%4] for i in ids)
        mid = sum(w[:4])
        return range(mid+sum(min(0,v) for v in w[:4]),
                     mid+sum(max(0,v) for v in w[:4])+1)
    result = decisive(None,12,fields,ids,pools,options=options,
                      limits=((4,6),(4,7)),whole=True)
    assert result
    def values(w):
        return options(None,2640,ids,w)
    assert all(filtered(a,values) for a in result)
    assert not hits(pools,ids,*result,values)
    print('one-dimensional fields, excess coefficients and hits',
          [(w[:4],[v-sum(w[:4]) for v in filtered((w,r),values)]) for w,r in result])


def single():
    coeff = (1,1,4,6)
    checked = 0
    for a in range(15):
        for w in product(*([x for x in range(-13,14) if (x-a*y)%15==0]
                            for y in coeff)):
            lo = sum(min(0,b) for b in w)
            hi = sum(max(0,b) for b in w)
            assert any((s-3*a)%15==0 for s in range(lo,hi+1))
            checked += 1
    print('reduced scalar lifts',checked)


def exact(points,x,y):
    # A vertical section is the convex hull of the singletons and the
    # intercepts between points on opposite sides of the vertical line.
    ys = [t for s,t in points if x==s]
    for (s,t),(a,b) in product(points,repeat=2):
        if s<x<a:
            ys.append(t+Fraction((b-t)*(x-s),a-s))
    return bool(ys and min(ys)<=y<=max(ys))


def geometry():
    ids = tuple(range(5))
    groups = ((((0,1),(1,0)),0),(((2,0),(3,0),(4,1)),1))
    vertices = [z for z in product(range(2),repeat=5)
                if z[0]==z[1] and 1<=2-z[2]-z[3]+z[4]<=2]
    def dot(u,z):
        return sum(a*b for a,b in zip(u,z))
    def values(w):
        out = [dot(w,z) for z in vertices]
        return range(min(out),max(out)+1)
    rng = Random(2476)
    costs = [0,0,0]
    for j in range(120):
        u,v = (tuple(rng.randint(-12,12) for _ in ids) for _ in range(2))
        if j%5==0:
            v = tuple(-2*x for x in u)
        if j%17==0:
            u = v = (0,)*5
        points = set((dot(u,z),dot(v,z)) for z in vertices)
        for s,t in product((0,3,8,14),repeat=2):
            x,y = [(w,{q:(h+sum(max(0,-a) for a in w))%q for q in (3,5)})
                   for w,h in ((u,s),(v,t))]
            truth = set()
            for a,b in product(filtered(x,values),filtered(y,values)):
                costs[0]+=1
                if exact(points,a,b):
                    truth.add((a,b))
                elif len(points)>1:
                    costs[1]+=1
            assert hits(groups,ids,x,y,values)==truth
            costs[2]+=1
    print('raw pairs, absent, residue calls',costs)


if __name__=='__main__':
    single()
    geometry()
    reduced()
