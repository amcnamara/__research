"""Check the mixed-modulus counting-width bounds on randomly renamed simple MGG graphs."""

from collections import Counter
from math import gcd, isqrt
from random import Random

from check_individualizing_prime_power_reference_hubs import graph_fixture
from individualizing_prime_side_reference_hubs import (
    arbitrary_side_line_tuple, line_relation, named_reference, prime, reference_indices, rooted_line,
)


def positioned_edges(q, labels, level, vertical, offsets):
    def point(i):
        index = q*level+i if vertical else q*i+level
        return labels[index]
    return [(point(i), point(j)) for i,j in offsets]


def mixed_parameters(q, labels):
    _,_,extra = reference_indices(q)
    anchors = tuple(labels[i] for i in (1,q+1,q,q+1))
    offsets = arbitrary_side_line_tuple(q,1)
    axes = tuple(positioned_edges(q,labels,1,vertical,offsets) for vertical in (False,True))
    return anchors, [labels[q*x+y] for x,y in extra], axes


def mixed_names():
    counts = Counter()
    for q in (65,70,72,77,105,143,210):
        plain = list(range(q*q))
        labels = plain.copy()
        Random(48000+q).shuffle(labels)
        regular,peel,extra = reference_indices(q)
        bad_size = q-len(regular)
        assert len(regular)>=2 and len(extra)<=bad_size**2+20*bad_size**3
        assert len(regular)-len(peel)<=10*bad_size**2
        baseline = named_reference(graph_fixture(q,plain), *mixed_parameters(q,plain))
        renamed = named_reference(graph_fixture(q,labels), *mixed_parameters(q,labels))
        assert all(renamed[v]==baseline[i] for i,v in enumerate(labels))
        counts['renamed hubs'] += len(renamed)
        counts['exceptional names supplied'] += len(extra)
        counts['two nonregular seed axes'] += int(1 not in regular)
    return dict(counts)


def uniform_line_width():
    counts = Counter()
    for q in (9,12,21,30,35,42,60,105,143,210):
        labels = list(range(q*q))
        Random(72001+q).shuffle(labels)
        graph = graph_fixture(q,labels)
        levels = list(range(q)) if q<=60 else sorted({0,1,q-1,110%q,*Random(q).sample(range(q),7)})
        pair_parameters = degenerate_points = 0
        for t in range(q):
            offsets = arbitrary_side_line_tuple(q,t)
            if offsets is None:
                degenerate_points += 2*q
                continue
            pair_parameters += 4*len(offsets)
            if t not in levels:
                continue
            for vertical in (True,False):
                seeds = positioned_edges(q,labels,t,vertical,offsets)
                assert all(v in graph[u] for u,v in seeds)
                expected = {labels[q*t+i if vertical else q*i+t] for i in range(q)}
                assert rooted_line(graph,seeds[0][0],seeds)==expected
                counts['reconstructed oriented lines'] += 1
                counts['checked seed edges'] += len(seeds)
        divisors = [d for d in range(1,q+1) if q%d==0]
        sum_gcd = sum((q//d)*sum(gcd(i,d)==1 for i in range(1,d+1)) for d in divisors)
        assert sum_gcd==sum(gcd(i,q) for i in range(q))
        assert pair_parameters <= 8*sum_gcd and degenerate_points<=6*q
        assert pair_parameters+degenerate_points<=(8*len(divisors)+6)*q
        counts['full-width parameter occurrences'] += pair_parameters+degenerate_points
    return dict(counts)


def semiprimes_and_failed_join():
    checked = max_exception = 0
    for q in range(64,2501):
        p = next((i for i in range(2,isqrt(q)+1) if q%i==0),None)
        if p is None or p==q//p or not prime(q//p):
            continue
        bad_size = q-sum(min(q//gcd(a,q),q//gcd(a+1,q))>8 and (2*a+1)%q!=0
                         and min(gcd(a,q),gcd(a+1,q))==1 for a in range(0,2*q,2))
        assert bad_size<=17
        checked += 1
        max_exception = max(max_exception,bad_size)
    q,t = 143,110
    graph = graph_fixture(q,list(range(q*q)))
    relation,_ = line_relation(graph,heavy=True)
    visible = [x for x in range(q) if q*x+t in relation[t]]
    assert visible==[0,65,66,77,78]
    assert gcd(2*t,q)==11 and gcd(2*t+1,q)==13
    return checked,max_exception,visible


if __name__=='__main__':
    print('Mixed-modulus named graphs',mixed_names(),flush=True)
    print('All-side line certificates and divisor budgets',uniform_line_width(),flush=True)
    print('Squarefree semiprimes, maximum exceptional size and side-143 joined row',semiprimes_and_failed_join())
