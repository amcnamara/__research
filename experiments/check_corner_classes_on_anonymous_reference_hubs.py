"""Literal, arithmetic, and local box controls for the fixed-width all-side reference theorem."""

from collections import Counter
from functools import lru_cache
from math import gcd, isqrt
from random import Random

from check_individualizing_prime_power_reference_hubs import graph_fixture, physical
from check_mixed_modulus_reference_hubs import positioned_edges
from corner_classes_on_anonymous_reference_hubs import (
    CornerRelation, defective_positions, low_degree_levels, name_with_corner_relation, steps,
)
from individualizing_prime_side_reference_hubs import arbitrary_side_line_tuple, peeling_indices


def missing_rows(relation,q):
    return {t for t in range(q) if frozenset(q*x+t for x in range(q)) not in relation.parts}


def names(graph,relation,labels,missing):
    q = isqrt(len(labels))
    _,_,extra = peeling_indices(q,missing)
    seed = tuple(labels[i] for i in (1,q+1,q,q+1))
    edges = arbitrary_side_line_tuple(q,1)
    axes = tuple(positioned_edges(q,labels,1,v,edges) for v in (False,True))
    return name_with_corner_relation(graph,relation,missing,seed,axes,[labels[q*x+y] for x,y in extra])


@lru_cache(maxsize=None)
def numbered_missing(q):
    graph = graph_fixture(q,list(range(q*q)))
    return missing_rows(CornerRelation(graph),q)


def physical_names(graph,labels):
    return names(graph,CornerRelation(graph),labels,numbered_missing(isqrt(len(labels))))


def graphs():
    counts = Counter()
    for q in (17,24,30,36,42,60,65,70,77,105,143,210):
        plain = list(range(q*q))
        graph = graph_fixture(q,plain)
        relation = CornerRelation(graph)
        miss = missing_rows(relation,q)
        assert miss=={t for t in range(q) if frozenset(q*t+y for y in range(q)) not in relation.parts}
        for part in relation.parts:
            assert len({u//q for u in part})==1 or len({u%q for u in part})==1
        for t in range(q):
            if len(steps(q,t))==4:
                defect = defective_positions(q,t)
                assert defect=={x for x in range(q) if q*x+t not in relation.good}
                assert len(defect)<=268
                counts['four-neighbor row sites'] += q
        base = names(graph,relation,plain,miss)
        labels = plain.copy()
        Random(95000+q).shuffle(labels)
        other = graph_fixture(q,labels)
        renamed = names(other,CornerRelation(other),labels,miss)
        assert all(renamed[u]==base[i] for i,u in enumerate(labels))
        counts['renamed hubs'] += q*q
        counts['pure completed parts'] += len(relation.parts)
        counts['entire recovered rows'] += q-len(miss)
        if q==143:
            assert len(miss)==3 and 110 not in miss
        if q==36:
            assert len(miss-low_degree_levels(q))==12
    return dict(counts)


def short_relation(q,t,limit):
    a,b = 2*t%q,(2*t+1)%q
    divisor = gcd(a,q)
    period = q//divisor
    inverse = pow(a//divisor,-1,period)
    for j in range(-limit,limit+1):
        value = -j*b
        if value%divisor:
            continue
        i0 = (value//divisor)*inverse%period
        for i in (i0,i0-period,period):
            if (i or j) and abs(i)+abs(j)<=limit and (i*a+j*b)%q==0:
                return i,j
    return None


def cyclic_row_completion(q,t,bad):
    """Use only good site-to-site edges initially, then close by true two-neighbor additions."""
    adjacent = steps(q,t)
    unseen = set(range(q))-bad
    largest = set()
    while unseen:
        u = unseen.pop()
        current,stack = {u},[u]
        while stack:
            v = stack.pop()
            for d in adjacent:
                w = (v+d)%q
                if w in unseen:
                    unseen.remove(w)
                    current.add(w)
                    stack.append(w)
        if len(current)>len(largest):
            largest = current
    remaining = set(range(q))-largest
    rounds = 0
    while remaining:
        add = {v for v in remaining if sum((v+d)%q not in remaining for d in adjacent)>=2}
        if not add:
            break
        remaining -= add
        rounds += 1
    return len(largest),rounds,len(remaining)


def box_cross(q,t,center,r,bad):
    a,b = 2*t%q,(2*t+1)%q
    points = {(center+i*a+j*b)%q:(i,j) for i in range(-r,r+1) for j in range(-r,r+1)}
    assert len(points)==(2*r+1)**2
    dirty_i = {points[v][0] for v in bad if v in points}
    dirty_j = {points[v][1] for v in bad if v in points}
    cross = {v for v,(i,j) in points.items() if i not in dirty_i or j not in dirty_j}
    assert len(points)-len(cross)<=len(bad)**2
    assert cross.isdisjoint(bad)
    assert set(range(-r,0))-dirty_i and set(range(-r,0))-dirty_j
    return cross


def large_boxes():
    counts = Counter()
    for q in (4093,10007,15015,30030):
        for t in Random(822+q).sample(range(q),36):
            if len(steps(q,t))!=4:
                continue
            bad = defective_positions(q,t)
            r = len(bad)+1
            if short_relation(q,t,4*r) is not None:
                continue
            largest,rounds,missed = cyclic_row_completion(q,t,bad)
            assert largest>=q-len(bad)*(2*r+1)**2 and missed==0 and rounds<=2*r
            if largest<q:
                counts['actual initially missing sites'] += q-largest
            counts['nonvacuous whole-row box certificates'] += 1
            counts['whole-row vertices'] += q
    # Both generators are nonunits, of coprime orders. This tests the universal radius itself.
    p,s = 5003,5009
    q = p*s
    a = p*((-pow(p,-1,s))%s)
    t = a*pow(2,-1,q)%q
    assert gcd(2*t,q)==p and gcd(2*t+1,q)==s
    assert short_relation(q,t,4*269) is None
    actual = defective_positions(q,t)
    for r,bad in ((len(actual)+1,actual),(269,set(range(268)))):
        for center in (0,t):
            cross = box_cross(q,t,center,r,bad)
            for step in (a,a+1):
                other = box_cross(q,t,(center+step)%q,r,bad)
                assert len(cross&other)>=2*r*(2*r+1)-2*len(bad)**2>0
                counts['tested adjacent box intersections'] += 1
                counts['overlapping clean vertices'] += len(cross&other)
    counts['large composite side'] = q
    return dict(counts)


if __name__=='__main__':
    print('Anonymous corner classes and intersections',graphs(),flush=True)
    print('Actual cyclic lines, short periods and adjacent clean boxes',large_boxes(),flush=True)
    outputs = []
    for seed,charge,aligned in ((233,0,False),(760,1,False),(409,1,True)):
        *counts,profile = physical(seed,charge,aligned,name_hubs=physical_names)
        outputs.append(profile)
        print('Actual parity triples, named hubs, gates and signed old columns',counts,flush=True)
    assert outputs[0]==outputs[2] and outputs[0]!=outputs[1]
