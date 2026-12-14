"""Test the real three-variable formula map with the other packet rows granted."""
from collections import Counter
from random import Random
import sys

from both_demand_kernels_without_color_or_link_indices import five, three, numbered
from check_anonymous_charge_lines_on_unsatisfiable_direct_prints import (
    Printed, Support, affine_vectors, assignment, choices, extend)
from check_shifted_ternary_planes_without_a_packet_index import same, torus
from relative_indexing_of_numbered_common_zero_kernels import align
from shared_integer_from_numbered_cubic_tables import Space


def observed_pulses(p, chosen, ctrl, rng, joiner):
    """No packets, endpoints, signs or truth assignment passed to the readers."""
    h = Counter()
    expected = {3:[],5:[]}
    keys = set()
    for i in chosen:
        q,seq,_ = p.packets[i]
        h.update(torus(q,seq,p,ctrl,rng))
        r = Counter()
        for t in seq:
            if abs(t)==p.last:
                r[()] += int(t<0)
            else:
                x = ctrl[abs(t)]^int(t<0)
                keys.add(x&-2)
                n = 4 if abs(t)==1 else 2 if abs(t)>p.last else 61
                h[x] = h[x^1] = n
                r[x&-2,] += 1-2*(x&1)
                r[()] += x&1
        expected[q].append(r)
    items = list(h.items())
    rng.shuffle(items)
    answer = {3:[],5:[]}
    print("restricted entries",sum(h.values()),len(items))
    for q,f in ((3,three),(5,five)):
        stats = {}
        f(dict(items),joiner=joiner,stats=stats,packet_rows=answer[q])
        assert len(answer[q])==len(expected[q])
        same(answer[q],expected[q],q,keys)
        print(q,stats)
    return answer


def adjust(p):
    """Choose all private links of one side separately at each torus."""
    counts = Counter()
    for b in (0,1):
        settings = p.word([0]*len(p.pools))
        fixed = {abs(t):v^int(t<0) for t,v in zip(p.mask,settings,strict=True)}
        fixed[1] = b
        fixed[p.last] = 0
        for q,s,_ in p.packets:
            links = [i for i in s if abs(i)>p.last]
            assert len(links) in (q,2*q)
            assert len(set(map(abs,links)))==len(links)
            assert len({i<0 for i in links[:q]})==1
            hits = sum(fixed[abs(i)]^int(i<0) for i in s if abs(i)<=p.last)
            # Realize (-hits) mod q as the sum of the first q literal values.
            k = -hits%q
            local = dict(fixed)
            for j,t in enumerate(links):
                local[abs(t)] = int(j<k)^int(t<0)
            assert not sum(local[abs(t)]^int(t<0) for t in s)%q
            counts[q,k] += 1
    return counts


def hybrid(p,chosen,ctrl,answer,b):
    """Splice the blind rows into the other 767 known packet rows."""
    names = {ctrl[j]:2*j-1 for j in range(6,p.start) if j!=p.last}
    systems = {q:Space(q,p.ids) for q in (3,5)}
    for q in (3,5):
        for r in numbered(answer[q],q,names,ctrl[1],b):
            systems[q].add(r)
    for k,(q,s,_) in enumerate(p.packets):
        if k in chosen:
            continue
        r = Counter()
        for i in s:
            j = abs(i)
            if j in (p.last,1):
                r[()] += (b if j==1 else 0)^int(i<0)
            else:
                r[()] += int(i<0)
                r[2*j-1,] += 1-2*int(i<0)
        systems[q].add(r)
    groups = [[(p.ids[i],int(p.mask[i]>0)) for i in g] for g in p.pools]
    return align({q:v.on(p.ids) for q,v in systems.items()},partition=groups)


def genuine(joiner):
    host = Support.small(3)
    yes,no = [Printed(host,mask,0,mode="direct") for mask in (254,255)]
    changed = [i for i,(x,y) in enumerate(zip(yes.packets,no.packets,strict=True)) if x!=y]
    observed = [i for i,(_,s,_) in enumerate(yes.packets) if -1 in s]
    assert changed==[21] and observed==[0,385]
    assert yes.packets[21][1][1:]==no.packets[21][1][1:]
    chosen = sorted(changed+observed)
    for mask,p in ((254,yes),(255,no)):
        rng = Random(75507)
        ctrl = {j:rng.getrandbits(159) for j in range(1,p.start)}
        print("activate",mask,len(p.packets),p.sizes(),adjust(p))
        answer = observed_pulses(p,chosen,ctrl,rng,joiner)
        for b in (0,1):
            a = hybrid(p,chosen,ctrl,answer,b)
            count = [sum(1 for _ in affine_vectors(a,q)) for q in (3,5)]
            assert count==[27,125]
            offered = list(choices(a))
            print("trial",mask,b,count,len(offered))
            assert len(offered)==int(mask==254 and b==0)
            for d in offered:
                assert tuple(x+1 for x in d)==host.unamplified(mask,(0,0,0),0,b)
                _,cost = extend(p,b,assignment(a.groups,d))
                assert cost==p.sizes()[1]


if __name__=="__main__":
    genuine(sys.argv[1])
