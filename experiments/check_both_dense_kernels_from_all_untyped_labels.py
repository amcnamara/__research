"""Merged physical masks in random order, then compare the original signed clauses."""
from collections import Counter
from itertools import repeat
from random import Random
import sys

from both_demand_kernels_without_color_or_link_indices import (
    endpoints, packets, observed, orient, placement, read)
from check_both_alignments_on_dense_signed_placements import extend
from check_shifted_ternary_planes_without_a_packet_index import printed, same
from check_the_short_packets_on_the_signed_profile_collision import packet
from dense_checks_on_numbered_demand_intervals import Dense
from joint_cover_on_reindexed_demand_checks import assignment, solve
from relative_indexing_of_numbered_common_zero_kernels import align
from two_numbered_demand_kernels_from_signed_streams import extreme, projected


def cuts(joiner):
    rng = Random(9276)
    ctrl = {i:rng.getrandbits(160) for i in range(1,101)}
    h = Counter()
    target = []
    for a in (0,1):
        seq = list(range(50*a+1,50*a+51))
        seq[::3] = [-i for i in seq[::3]]
        h.update(packet(5,seq,a,ctrl,rng))
        for i in seq[:-1]:
            x = ctrl[abs(i)]
            h[x] = h[x^1] = 2
        target.append((a,tuple(sorted(ctrl[abs(i)]^(i<0) for i in seq[:-1]))))
    stats = {}
    got = packets(h,joiner=joiner,stats=stats)
    print("cut/connected",stats)
    assert stats["cut"]==[70]*6+[138]*2 and got==tuple(target)
    assert packets(h,joiner=joiner,quick=False)==got


def labels(h):
    """Encounter each event once before placing its remaining anonymous copies."""
    return list(h)+[x for x,n in h.items() for x in repeat(x,n-1)]


def verifier(p,ctrl,forms,report,bit):
    """Use the private chart only after the two configurations are returned."""
    naming = {ctrl[(j+1)//2]^b:(j,b) for j in p.ids for b in (0,1)}
    selected = {i:naming[forms[i]] for g in report.groups for i,_ in g}
    assert set(j for j,b in selected.values())==set(p.ids)
    declared = projected(((q,a) for q,a,_ in p.packets),p.last,p.sign,bit,p.ids)
    for q in (3,5):
        rows = []
        for r,c in zip(report.checks[q],report.constants[q],strict=True):
            row = Counter({():c-59*sum(r)})
            for g,a in zip(report.groups,r,strict=True):
                for i,s in g:
                    j,b = selected[i]
                    event = s^b
                    row[j,] += a*(2*event-1)
                    row[()] += a*(1-event)
            rows.append(row)
        same(rows,declared[q],q,p.ids)
    print("affine spans",bit,len(selected),sum(b for j,b in selected.values()),
          [len(report.checks[q]) for q in (3,5)],report.constants)
    return selected


def full(p,seed,joiner,flip):
    h,ctrl = printed(p,seed)
    forms = labels(h)
    assert len(forms)==p.sizes()[2]
    print("received",len(forms),len(h),p.sign,flip)
    del h
    stats = {}
    reply = observed(forms,ctrl[1]^flip,joiner=joiner,stats=stats)
    witness,output = placement(reply)
    assert witness==p.sign^flip
    print("recovered",stats)
    total = 0
    for visible,a in enumerate(reply):
        bit = visible^flip
        v = endpoints(a,visible)
        if a.centered:
            r = solve(a.checks,len(a.groups))
            v = r.excess if v is None else v
            print("opposite",r.dimensions,r.uncovered,v)
        else:
            assert v==(13*visible,)*len(p.pools)
            print("without search",v,"coset control",extreme(a,25))
        chosen = None if v is None else assignment(a.groups,v)
        if visible==witness:
            assert chosen==output
        selected = verifier(p,ctrl,forms,a,bit)
        for g in a.groups:
            for i,s in g:
                j,b = selected[i]
                assert (s^b^flip)==int(p.mask[p.ids.index(j)]>0)
        assert a.centered==(bit!=p.sign)
        assert (v is None)==(a.centered and len(p.pools)==1)
        if chosen is not None:
            raw = {j:chosen[i]^b for i,(j,b) in selected.items()}
            w,count = extend(p,bit,raw)
            assert count==p.sizes()[1]
            total += count
    print("literal comparisons",total)


def wide(seed,flip):
    """Only the orientation stage. Grant each individual projected packet."""
    rng = Random(seed)
    n = 52
    a = tuple(int(i<25) for i in range(n))
    b = tuple(-2*int(25<=i<51) for i in range(n))
    p = Dense({3:[a],5:[b]},1,seed)
    ctrl = {i:rng.getrandbits(120) for i in range(1,p.start)}
    forms = {j:ctrl[(j+1)//2] for j in p.ids}
    groups = []
    for g in p.pools:
        random_sign = rng.randrange(2)
        groups.append([(p.ids[i],int(p.mask[i]>0)^random_sign) for i in g])
        rng.shuffle(groups[-1])
    rng.shuffle(groups)
    local = {3:[],5:[]}
    for q,seq,_ in p.packets:
        r = Counter()
        for u in seq:
            if abs(u)==p.last:
                r[()] += p.sign^(u<0)
            else:
                event = ctrl[abs(u)]^(u<0)
                r[event&-2,] += 1-2*(event&1)
                r[()] += event&1
        factor = rng.randrange(1,q)
        local[q].append({k:v*factor%q for k,v in r.items()})
    stats = {3:{},5:{}}
    active = orient(forms,groups,ctrl[1]^flip,local,stats)
    assert stats["oriented"]==51
    assert set(stats[3]["endings"])==set(range(3,39,5))
    assert 38 in stats[5]["endings"]
    missing = set(p.pools[-1])
    lookup = {j:i for i,j in enumerate(p.ids)}
    for g in active:
        for j,s in g:
            if lookup[j] not in missing:
                assert s==int(p.mask[lookup[j]]>0)^flip
    target = projected(((q,seq) for q,seq,_ in p.packets),p.last,p.sign,p.sign,p.ids)
    chart = align(target,partition=active)
    try:
        extreme(chart,10**20)
    except OverflowError:
        pass
    else:
        raise AssertionError("honest coset should exceed cap")
    d = endpoints(chart,p.sign^flip)
    assert d==(13*(p.sign^flip),)*n
    raw = assignment(active,d)
    x = [raw[p.ids[i]]^int(p.mask[i]<0) for i in range(p.n)]
    p.controls(p.sign,x)
    print("51 active, one absent",flip,len(p.packets),3**51,stats)


if __name__=="__main__":
    assert read([],[],0,0) is None
    assert read([[0,1,10**30]]*8,[0]*8,3,1) is None
    wide(71771,0)
    wide(71773,1)
    cuts(sys.argv[1])
    full(Dense({3:[(1,)],5:[(1,)]},1),76112,sys.argv[1],0)
    full(Dense({3:[(1,-1)],5:[(1,1)]},0),76512,sys.argv[1],1)
