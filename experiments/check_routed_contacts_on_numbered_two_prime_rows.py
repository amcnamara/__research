"""Signed routed interface, failed partial router and old subset clock."""
from itertools import combinations
from math import comb
from check_disagreement_of_adjacent_public_matching_charges import printed,holds
from matching_two_external_contacts_before_routing_tied_public_rows import (
    PairedEnds,direct,ports as scan,routed,
)

import networkx as nx

def intake(k):
    # Transfer occupancy on mutable positions. Right vertices are slots.
    rows=[[] for _ in range(k)]
    wires=list(range(k))
    right=[]
    def site(inputs):
        idx=len(right)
        assert len(inputs)==3
        for i in inputs:
            rows[i].append(idx)
        right.append(tuple(inputs))
    def swap(a,b):
        x=len(rows)
        rows.extend(([],[]))
        for j in (a,b):
            site([wires[j],x,x+1])
        wires[a]=x
        wires[b]=x+1
    def seal(vs):
        x=len(rows)
        rows.extend(([],[]))
        for j in vs:
            site([wires[j],x,x+1])
    def route(vs):
        if len(vs)==3:
            seal(vs)
            return
        d=2 if len(vs)%2==0 else 3
        assert len(vs)%(3*d)==0
        for i in range(0,len(vs),d):
            u=vs[i:i+d]
            swap(u[0],u[1])
            if d==3:
                swap(u[1],u[2])
                swap(u[0],u[1])
        for j in range(d):
            route(vs[j::d])
    return rows,right,site,swap,seal,route

def ports(G,flexible=True):
    k=len(G)
    rows,right,site,swap,seal,route=intake(k)
    if flexible:
        route(list(range(k)))
    else:
        assert k==6
        swap(0,1)
        seal([0,2,3])
        seal([1,4,5])
    for i in range(2*k//3):
        site([j for j,pair in enumerate(G) if i in pair])
    assert len(rows)==len(right) and all(len(set(r))==3 for r in rows)
    return tuple((i,j) for i,row in enumerate(rows) for j in row)

def prism(h):
    return tuple((a*h+i,a*h+(i+1)%h) for a in range(2) for i in range(h))+tuple((i,h+i) for i in range(h))

def reject(h):
    return tuple(e for i in (1,4,7)
                 for e in ((0,i),(i,i+1),(i,i+2),(i+1,i+2),(i+1,i+2)))+tuple((i,i+1) for i in range(10,2*h,2) for r in range(3))

def emit(t,tied,seed=1361):
    blocks=[list(range(7+3*i,10+3*i)) for i in range(len(t))]
    charts=[]
    n=len(t)//3
    for j,q in enumerate((3,5)):
        for v in range(n):
            s=[site for e,b in zip(t,blocks,strict=True) if e[j]==v for site in b]
            assert len(s)==9
            extra=([-1,-6] if v not in tied else [1,6]) if q==3 else [-1]
            charts.append((q,s+extra))
    return printed(blocks,charts,lambda a,b:a==1 or a==0 and b==0,seed,side=6)

def original(G,flexible=True,seed=1361):
    return emit(ports(G,flexible),tuple(range(len(G))),seed=seed)


def geometry():
    from types import SimpleNamespace
    from random import Random
    r=Random(1361)
    for h in (2,3,4,6,8,9,12,18,27):
        for f in ((False,True) if h==2 else (True,)):
            t=ports(prism(h),f)
            n=len(t)//3
            for _ in range(3):
                a,b=r.sample(range(n),n),r.sample(range(n),n)
                edges={j:(a[x],b[y]) for j,(x,y) in enumerate(t)}
                m=SimpleNamespace(edges=edges,n=n,all_or_none=set(a[:3*h]))
                p,=scan(m)
                assert routed(p)==f
                if h<=3:
                    num=sum(p.inside(z) is not None for z in combinations(p.entry,h))
                    assert num==(comb(3*h,h) if f else 13)
            print("geometry",h,f,n,flush=True)


def inspect(G,flexible=True,leads=False):
    rows,(blocks,names,leaves,raw)=original(G,flexible)
    k=len(G)
    print("input",k,flexible,len(rows),len(names)-1,flush=True)
    model=PairedEnds(rows)
    assert len(model.all_or_none)==k
    log=[]
    w=direct(model,log)
    c,=log
    assert routed(c)==flexible
    paid=comb(k,k//3)
    assert not nx.is_bipartite(c.exterior)
    assert len(c.vertices)==2*(model.n-k)+k//3
    assert c.size==2*k//3
    cover=nx.max_weight_matching(nx.Graph(G),maxcardinality=True)
    assert c.matched==len(cover)
    print("recovered",model.n,model.bit,len(c.vertices),c.matched,c.size,c.status,paid,flush=True)
    if flexible:
        assert bool(w)==(2*c.matched==c.size)
    if paid>len(rows):
        try:
            model.active()
        except ValueError:
            pass
        else:
            raise AssertionError("old cap expected")
    else:
        reference=model.word()
        assert reference and all(holds(row,reference) for row in rows)
    if k==6:
        good=[taken for taken in combinations(sorted(c.entry),2) if c.inside(taken) is not None]
        assert len(good)==(15 if flexible else 13)
        print("small",len(good),sorted(c.taken),bool(w),bool(reference),flush=True)
        if not flexible:
            assert c.status=="interior" and w is None
    if w:
        assert len(w)==len(names)-1 and all(holds(r,w) for r in rows)
        b={i:w[abs(x)]^int(x<0) for i,x in enumerate(names) if i}
        assert all(holds(r,b) for r in raw)
        t=ports(G,flexible)
        forced=[x for i,(x,y) in enumerate(t) if x<k and b[leaves[i,0,0]]]
        assert all(forced.count(j) in (0,3) for j in range(k))
        active=sorted(set(forced))
        assert sorted(x for i in active for x in G[i])==list(range(c.size))
        print("full",len(b),active,flush=True)
        if leads:
            from compressed_public_address_on_a_verified_sat_assignment import Selector
            from check_complete_ranked_public_words_from_shuffled_demand_clauses import lead
            for sign in (0,1):
                s=Selector(w,rows,sign)
                print("full leads",sign,s.labels,s.Q,lead(s),flush=True)
    return model.bit


if __name__=="__main__":
    import sys
    if "large" in sys.argv:
        inspect(prism(9),leads=True)
    elif "negative" in sys.argv:
        inspect(reject(9))
    elif "physical" in sys.argv:
        from check_odd_prefixes_before_generating_a_public_pair import physical
        physical((0,1))
    else:
        geometry()
        edges=tuple(combinations(range(4),2))
        inspect(edges,False)
        inspect(edges,True,leads=True)
