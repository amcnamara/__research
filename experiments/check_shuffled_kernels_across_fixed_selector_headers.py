"""Compare literal activations on a common body, retaining every label."""
from collections import Counter
from itertools import combinations
from random import Random
import sys

from check_anonymous_charge_lines_on_unsatisfiable_direct_prints import (
    Printed, Support, Queries, choices, assignment, extend)
from check_both_dense_kernels_from_all_untyped_labels import labels, verifier
from check_shifted_ternary_planes_without_a_packet_index import masks, torus
from reading_fixed_activation_headers_on_numbered_demands import locate, observed


def fixture(mode,mask,*,query=0,fixed=()):
    # x=13+beta, 5x+y=5-10*mask. Opposite forced b for a single pin.
    k = Queries({3:((1,0),(2,1)),5:((1,0),(0,1))},{3:(2,2),5:(3,0)},1,2)
    return Printed(Support(k,((1,),)),mask,query,fixed=fixed,mode=mode)


def header(p,ctrl):
    marker = ctrl[1]
    a,b = [p.substitute(i)[1] for i in (0,1)]
    events = {1:marker,2:marker,3:0,4:0,5:0,p.last:0}
    for j in range(p.last+1,p.start):
        events[j] = (a[j]^(marker if b[j]!=a[j] else 0)) if j in a else ctrl[j]
    h = Counter(f^v for f in events.values() for v in (0,1))
    for row in p.header:
        forms = [events[abs(t)] for t in row]
        bits = {v&-2 for v in forms if v>=2}
        assert len(bits)<=1
        f = next(iter(bits),0)
        forbidden = sum(int(t<0)<<j for j,t in enumerate(row))
        idx = [sum(((v&1)^int(k and v>=2))<<j for j,v in enumerate(forms)) for k in (0,1)]
        assert forbidden not in idx
        for j in range(8):
            if j!=forbidden:
                h[int(idx[0]==j)^(f if (idx[0]==j)!=(idx[1]==j) else 0)] += 1
    return h,events


def packet(p,r,events):
    def shift(i):
        x = events.get(abs(i))
        if x in (0,1):
            return -p.last if x^int(i<0) else p.last
        if x is not None and (x&-2)==(events[1]&-2):
            return -(1 if x==events[1] else -1) if i<0 else (1 if x==events[1] else -1)
        return i
    return [shift(t) for t in r]


def source(p,seed):
    rng = Random(seed)
    ctrl = {j:rng.getrandbits(159) for j in range(1,p.start)}
    data,log = masks(p,seed+1)
    rg = Random(seed+1)
    ctrl.update({(j+1)//2:rg.getrandbits(159) for j in p.ids})
    h,events = header(p,ctrl)
    counts = Counter(data)
    assert sum(counts.values())==log["total"]
    h.update(counts)
    for q,s,_ in p.packets:
        h.update(torus(q,packet(p,s,events),p,ctrl,rng))
    order = list(h)
    rng.shuffle(order)
    return {x:h[x] for x in order},ctrl


def footprint(a,b,balanced):
    assert a.packets==b.packets and a.mask==b.mask and a.swaps==b.swaps
    assert len(a.header)==len(b.header)
    assert sum(u!=v for u,v in zip(a.header,b.header,strict=True))==(4 if balanced else 1)
    for k in (1,2):
        def tally(p):
            return Counter(r for row in p.header for r in combinations(row,k))
        assert (tally(a)==tally(b))==balanced


def full(mode,joiner):
    a,b = (fixture(mode,m) for m in (0,1))
    footprint(a,b,mode=="balanced")
    for mask,p in enumerate((a,b)):
        h,ctrl = source(p,56604+mask)
        forms = labels(h)
        assert len(forms)==p.sizes()[2]
        assert locate(h).event==(ctrl[1]&-2)
        print(mode,mask,len(forms),len(h),locate(h))
        del h
        stats = {}
        head,reports = observed(forms,joiner=joiner,stats=stats)
        assert head.query and head.copies==14 and head.variables==1
        assert head.event==ctrl[1]==stats["source_marker"]
        print("marker",mask,ctrl[1]&1)
        print("recovered",stats[3]["planes"],stats[3]["shifts"],stats[5]["shifts"])
        for bit,a in enumerate(reports):
            options = list(choices(a))
            truth = bit
            assert len(options)==int(mask!=truth)
            chosen = [assignment(a.groups,d) for d in options]
            raw,_ = p.substitute(truth)
            select = verifier(raw,ctrl,forms,a,truth)
            print("trial",mask,truth,options)
            for w in chosen:
                _,cost = extend(p,truth,{j:w[i]^v for i,(j,v) in select.items()})
                assert cost==p.sizes()[1]


if __name__=="__main__":
    for mode in sys.argv[2:] or ("single","balanced"):
        full(mode,sys.argv[1])
