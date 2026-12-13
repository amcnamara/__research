"""Check every controlled suffix and both physical signs. Only small systems are expanded."""
from collections import Counter
from fractions import Fraction as F
from math import ceil

import networkx as nx

from check_six_path_contacts_at_two_closed_prism_endpoints import (
    Comb,PathSampler,Probe,count,insist_failure,price,probe,services)
from check_the_margin_at_six_prism_contacts_by_direct_elimination import (
    HEAT,HIGH,LOW,chosen_masks,envelope,incidence,totals)
from seven_prism_contacts_with_one_target_untouched import (
    SCHEMES,Seven,bit,contacts,estimate,join,signed)
from six_contacts_with_an_untouched_closed_prism_endpoint import Untouched


def check(h,weights,small):
    a,b,c,d,e=weights
    expected={(1,0,0,0,0):3*a,(0,0,0,0,0):b,(1,0,0,0,1):3*c,
              (0,0,0,0,1):d,(0,0,0,1,0):e}
    got,width=incidence(h)
    assert got==expected and width==5
    assert nx.is_connected(nx.Graph([(v,h.n+i) for i,row in enumerate(h.pairs)
                                      for v in row+(h.sources[i],)]))
    seen=0
    if small:
        masks=chosen_masks(h)
        assert len(masks)==len({frozenset(m) for m in masks})==sum(got.values())
        assert Counter(tuple(int(x in m) for x in (0,1,2,*h.pairs[3]))
                       for m in masks)==got
    for inv in (False,True):
        split=signed(h,inv)
        assert split.program.advances(3) and split.program.m*9==price(h.n//3)['variables']
        j=9*(h.n+3)+1-inv
        insist_failure("at most six",lambda: Untouched(h.triples,j))
        if not small:
            insist_failure("degree-five",lambda: PathSampler(h.triples,j))
        s=PathSampler(h.triples,j,epsilon=None)
        assert not s.disabled and len(s.breaks)==1
        assert [len(p) for _,p,_ in s.paths]==[7,4,2]
        fixed,mode=s.data.mark
        assert fixed in s.fixed and mode==inv
        edge={s.owner[i] for i in s.data.require[fixed]}
        touched={i for k,i in s.delete}
        assert len(touched)==len(s.delete)==7 and len(edge)==2
        free,=edge-touched
        other,=edge&touched
        assert s.adj[free]>>other&1
        assert (s.adj[free].bit_count(),s.adj[other].bit_count())==(
            (2,1) if small else (6,6))
        if not small:
            assert all(s.adj[i].bit_count()==6 for i in touched)
        signature={}
        for row in s.both.rows:
            on=int(bool(row.active))
            assert row.ranges[:2]==((7*on,7*on),(0,0))
            occ=row.required
            assert occ in (0,1<<free,1<<other) and (row.bit^inv)==bool(occ)
            if on:
                assert not any((occ|row.free)>>u&1 for u in touched)
            per=s.residual.partition(row.free)
            start,stop=row.ranges[-1]
            assert row.mass==per*(stop-start+1)
            for k in range(start,stop+1):
                key=(on,k,occ)
                assert key not in signature
                signature[key]=per
                assert s.blocked([7*on,0,k])==(sum(1<<u for u in touched) if on else 0)
                word=s.lift_if_legal(row,[7*on,0,k],occ)
                out=services(split,word,small)
                assert out[split.program.marker]^inv==bool(occ)
                if not on and not occ:
                    assert out[1:]==bytes([1,0,0,0,1,0,0,0,1])*split.program.m
                seen+=1
        assert signature=={**{(1,k,0):a for k in range(3)},
                           **{(1,k,1<<free):c for k in range(3)},
                           (0,0,0):b,(0,0,1<<free):d,(0,0,1<<other):e}
        if small:
            for m in masks:
                out=services(split,h.selection(m),True)
                assert out[split.program.marker]^inv==bool(m.intersection(h.pairs[3]))
    prob=F(3*c+d+e,sum(got.values()))
    print("labels, incidence width, entries, representatives, XOR",
          len(h.triples),width,len(got),seen,float(prob),flush=True)
    return prob


def systems():
    h=join(nx.Graph([(0,1),(0,2),(3,4),(5,6),(6,7)]))
    assert check(h,(1,30,1,15,30),True)==F(48,81)
    assert h.n==48
    g=nx.complete_bipartite_graph(2,5)
    results=[]
    for v in (0,2):
        Z,D=count(g),count(g,[v])
        assert (Z,D)==(35,33 if v==0 else 19)
        h=contacts(g,v)
        assert h.n==3*(58+46*g.size())
        d=Z**5*D**5*(Z**6+D**6)**6
        w=Z**46,Z**10*(Z**6+D**6)**6,Z**41*D**5,d,d
        results.append(check(h,w,False))
        assert results[-1]==bit(F(D,Z))
    assert results[0]-results[1]>F(1,2)
    base=nx.cycle_graph(3)
    tiny=Seven(Probe(base,0,Comb(()),0),5,4)
    for inv in (0,1):
        assert 9*tiny.program(inv).m==tiny.inventory()['variables']
    job=Seven(probe(base,0,F(3,4),F(1,128)),5,4)
    print("calibrated depth, size, triangles, symbolic pivots",job.base.amplifier,
          job.size(),job.triangles(),job.inventory()['pivots'],flush=True)

def rates(depth):
    return (envelope(LOW,depth)[1],envelope(HIGH,depth)[0])


def check_calibration():
    first,last=F(63817,10**6),F(733908,10**6)
    x,y=rates(80)
    assert x<=first and y>=last
    zero,one=1/(1+first),1/(1+last)
    assert bit(zero,1)-bit(one,1)<F(1,2)
    print("bounds on signal odds, single and triple gaps",
          float(x),float(y),float(bit(zero,1)-bit(one,1)),float(bit(zero)-bit(one)))
    for mode,(depth,cut,gamma,mult) in SCHEMES.items():
        a,b=(first,last) if mode=="full" else rates(depth)
        hi,lo=bit(1/(1+a)),bit(1/(1+b))
        margin=min(hi-cut,cut-lo)-F(1,4)-HEAT
        assert margin>gamma and mult==ceil((F(1,200)/gamma)**2)
        print(mode,"probabilities, net slack, multiplier",float(hi),float(lo),
              float(margin),mult,flush=True)
    for k in range(64):
        p,q=envelope(LOW,k),envelope(HIGH,k)
        assert bit(1/(1+min(p[0],q[0])))-bit(1/(1+max(p[1],q[1])))<F(1,2)


def insertion(g):
    eps,delta=F(1,5),F(1,10)
    m=2*len(g)
    tau=eps/(200*m)
    calls=3*m*ceil(1/tau).bit_length()
    trials=20000*ceil(calls/delta).bit_length()
    levels=0
    while F(1,2**(1+levels))>tau:
        levels+=1
    z=count(g)
    out=[]
    for mode,(depth,cut,gamma,mult) in SCHEMES.items():
        a,b=F(1,2),F(1)
        log=Counter()
        def challenge(job,n):
            nonlocal a,b
            p=job.base
            assert n==trials*mult and p.amplifier%2==0 and p.amplifier>=depth
            assert F(109,100)**(p.amplifier-depth)*tau/8>F(1,200)
            leaves=5**p.amplifier
            edges=5*((leaves-1)//4)+leaves*(p.graph.size()+p.field.size+sum(p.field.sides)+1)
            assert job.triangles()==58+46*edges
            sites=486*job.triangles()
            N=76*((3*sites+8)//6)
            assert job.inventory()['bundles']==N
            assert job.inventory()['pivots']==N*(7*(2*N+31)+6)//2
            q=totals(len(p.graph),tuple(sorted(p.graph.edges())),p.root)
            threshold=(a+b)/2
            lo,hi=envelope(q*p.field.ratio,p.amplifier)
            if q<=threshold-tau:
                assert bit(1/(1+hi))-HEAT-F(1,4)>cut+gamma
                reply=True
            elif q>=threshold+tau:
                assert bit(1/(1+lo))+HEAT+F(1,4)<cut-gamma
                reply=False
            else:
                log['gray']+=1
                reply=log['decisions']%2==1
            if reply:
                b=threshold
            else:
                a=threshold
            log['decisions']+=1
            log['draws']+=n
            if log['decisions']%levels==0:
                assert b-a<=tau and abs(q-(a+b)/2)<=2*tau
                a,b=F(1,2),F(1)
            return ceil(cut*n)-int(not reply)
        y=estimate(g,eps,delta,challenge,mode=mode)
        assert log['decisions']==3*m*levels and abs(z-y)<eps*z
        assert log['draws']==trials*mult*log['decisions']
        out.append(y)
        print(len(g),mode,z,float(y),dict(log),flush=True)
    assert out[0]==out[1]


if __name__=="__main__":
    check_calibration()
    systems()
    for g in (nx.complete_graph(7),nx.complete_bipartite_graph(6,6),
              nx.disjoint_union(nx.complete_graph(7),nx.complete_graph(7))):
        insertion(g)
