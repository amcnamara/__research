"""Named lines on anonymous simple MGG graphs and signed columns of actual recovered gates."""

from collections import Counter
from itertools import product
from math import isqrt
from random import Random

from check_counting_logic_through_reference_hubs import reverse_colors, source_pair
from individualizing_prime_side_reference_hubs import (
    line_relation, named_power_reference, named_prime_reference, power_indices, prime,
    received_reference, signed_profiles,
)
from native_reprint_of_robust_matching_losses import raw_parity_rows
from recover_old_clauses_from_robust_reprints import decode_scopes
from robust_matching_repairs_on_four_row_lifts import RobustMatchingLift, colored_links
from sampler_local_views import mgg_edges


def graph_fixture(q,labels):
    graph = {v:set() for v in labels}
    for u,v in mgg_edges(q):
        graph[labels[u]].add(labels[v])
        graph[labels[v]].add(labels[u])
    return graph


def parameters(q,labels,use_power):
    if use_power:
        _,_,ex = power_indices(q)
        pivot = 1
    else:
        exceptional = [i for i in range(q) if (2*i)%q==0 or (2*i+1)%q==0 or (4*i+1)%q==0]
        ex = list(product(exceptional,repeat=2))
        pivot = pow(2,-1,q)
    anchors = (pivot,q+pivot,pivot*q,pivot*q+1)
    return tuple(labels[i] for i in anchors),[labels[q*x+y] for x,y in ex]


def grids():
    totals = Counter()
    for q in (11,13,17,19,23,29,31,37,41,43,47,64,81,121,125,128,169):
        use_power = not prime(q)
        rng = Random(30000+q)
        labels = list(range(q*q))
        rng.shuffle(labels)
        graph = graph_fixture(q,labels)
        seed,ex = parameters(q,labels,use_power)
        f = named_power_reference if use_power else named_prime_reference
        names = f(graph,seed,ex)
        assert len(set(names.values()))==q*q
        plain = list(range(q*q))
        baseline = f(graph_fixture(q,plain),*parameters(q,plain,use_power))
        assert all(names[v]==baseline[k] for k,v in enumerate(labels))
        totals['renamed grid vertices'] += q*q
        if q<=31 or q in (64,81):
            _,parts = line_relation(graph,heavy=use_power)
            inv = {v:divmod(i,q) for i,v in enumerate(labels)}
            for part in parts:
                assert len({inv[v][0] for v in part})==1 or len({inv[v][1] for v in part})==1
            totals['pure edge-class components'] += len(parts)
        totals['supplied exceptional names'] += len(ex)
    return dict(totals)


def power_inventories():
    checks = worst = 0
    for p in (2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67):
        q=p
        while q<25000:
            if q>=64:
                regular,peel,ex = power_indices(q)
                bad = set(range(q))-set(regular)
                assert len(bad)<=17 and len(regular)-len(peel)<=10*len(bad)**2
                assert len(ex)<=17**2+20*17**3
                if p==2:
                    assert len(ex)==256
                # Check actual unique outside neighbors in the cyclic line; all steps are modulo q.
                for t in Random(q).sample(peel,min(25,len(peel))):
                    remaining = bad.copy()
                    steps = (2*t,-2*t,2*t+1,-2*t-1)
                    while remaining:
                        counts = Counter((v+d)%q for v in remaining for d in steps)
                        outside = {v for v,n in counts.items() if n==1 and v not in remaining}
                        forced = {v for v in remaining if any((v+d)%q in outside for d in steps)}
                        assert forced
                        remaining -= forced
                        checks += len(forced)
                worst = max(worst,len(ex))
            q *= p
    return checks,worst


def physical(seed,charge,aligned=False,name_hubs=None):
    old = source_pair((charge,),aligned)
    lift = RobustMatchingLift(old,13,reference_links=reverse_colors if seed%2 else colored_links)
    perm = list(range(1,2*lift.fibers+1))
    Random(seed).shuffle(perm)
    scopes = {tuple(sorted(perm[i-1] for i in row)) for row,_ in raw_parity_rows(lift)}
    _,geo = decode_scopes(scopes,76*len(scopes),19,retain_geometry=True)
    graph,hubs,attached = received_reference(geo)
    lookup = {frozenset(s):key for key,s in hubs.items()}
    labels = [lookup[frozenset(perm[2*f+i] for r in lift.modules[h] for f in r for i in (0,1))]
              for h in lift.hubs[0]]
    q = isqrt(len(labels))
    assert q==17 and graph==graph_fixture(q,labels)
    names = (named_prime_reference(graph,*parameters(q,labels,False))
             if name_hubs is None else name_hubs(graph,labels))
    measured = signed_profiles(geo.final_clauses,attached,names)
    gates = [b-1 for a,b in lift.clause_gates]
    expected_attached = {g:[labels[i] for i,m in enumerate(lift.occurrences[0]) if m//6==g] for g in gates}
    expected = signed_profiles(dict(zip(gates,old)),expected_attached,names)
    assert measured==expected
    return len(scopes),len(hubs),len(gates),sum(measured.values()),measured


if __name__=='__main__':
    print('Anonymous graph reconstructions',grids(),flush=True)
    print('Prime-power exceptional and single-neighbor certificates',power_inventories(),flush=True)
    outputs=[]
    for args in ((151,0,False),(848,1,False),(667,1,True)):
        *counts,profile = physical(*args)
        outputs.append(profile)
        print('True parity rows, named hubs, named clause gates and original variable columns',counts,flush=True)
    assert outputs[0]==outputs[2] and outputs[0]!=outputs[1]
