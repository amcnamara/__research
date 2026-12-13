"""Eight distant layers. Eliminate the real ternary rows before using the phase formula."""
from collections import Counter
from fractions import Fraction as F
from math import ceil,prod

import networkx as nx

from check_seven_or_eight_matched_layers_at_a_prism_edge import two_ends
from check_six_path_contacts_at_two_closed_prism_endpoints import (
    PathSampler,count,insist_failure,probe,services)
from check_the_margin_at_six_prism_contacts_by_direct_elimination import (
    HEAT,HIGH,LOW,chosen_masks,envelope,incidence,totals)
from keeping_the_paths_away_from_the_prism_marker import (
    BATCHES,CUT,EXP,SAFETY,Fan,FarContacts,ShortPaths,estimate,
    layers,local_interval,ring,sectors,signed,system)

FIRST=F(63817,10**6)
LAST=F(733908,10**6)


def trial(depth,arity,tails,copies):
    g=nx.cycle_graph(3)
    h=system(g,0,tails,depth=depth,arity=arity,copies=copies)
    expected=Counter()
    Z,D=4,3
    k=prod(t+1 for t in tails)
    for i,(a,b) in enumerate(sectors(depth,arity)):
        weights=D**copies*k if i else Z**copies
        expected[i,0,0,0,0]=weights*a*a
        expected[i,0,0,0,1]=expected[i,0,0,1,0]=weights*a*b
    masses,width=incidence(h)
    assert masses==expected
    graph=nx.Graph([(v,h.n+i) for i,r in enumerate(h.pairs) for v in r+(h.sources[i],)])
    assert nx.is_connected(graph)
    small=masses.total()<=200
    if small:
        masks=chosen_masks(h)
        assert len(masks)==len({frozenset(x) for x in masks})==masses.total()
        assert Counter(tuple(int(i in m) for i in (0,1,2,*h.pairs[3])) for m in masks)==masses
    for inv in (False,True):
        split=signed(h,inv)
        assert split.program.advances(3)
        j=9*(h.n+3)+1-inv
        p=PathSampler(h.triples,j,epsilon=None)
        assert not p.disabled and len(p.breaks)==len(tails)
        assert len(p.direct)==len(tails)-1 and len(p.delete)==2*arity**depth+copies
        if arity==5:
            insist_failure("degree-five",lambda: PathSampler(h.triples,j))
        assert p.both.mass==masses.total()
        table=Counter()
        for row in p.both.rows:
            on=int(bool(row.active))
            assert len(row.active)==len(tails)*on
            x,y,w=row.ranges[:3]
            assert x==(on*len(p.delete),)*2
            assert all(row.ranges[1+2*i]==(0,0) for i in range(len(tails)))
            assert row.required.bit_count()<=1 and bool(row.required)==row.bit^inv
            table[on,row.bit^inv]+=row.mass
            lengths=tuple(lo for lo,_ in row.ranges)
            word=p.lift_if_legal(row,lengths,row.required)
            assert services(split,word,False)[split.program.marker]==row.bit
        assert table=={(i,s):masses[i,0,0,0,s]*(s+1) for i in [0,1] for s in [0,1]}
        if depth<=8:
            insist_failure("within eight",lambda: FarContacts(h.triples,j))
        else:
            adj=FarContacts(h.triples,j)
            l,u=adj.interval
            assert l<=F(sum(table[i,1-inv] for i in (0,1)),table.total())<=u
        if small:
            for m in masks:
                x=services(split,h.selection(m),True)
                assert x[split.program.marker]^inv==bool(m.intersection(h.pairs[3]))
    print(depth,arity,k,len(tails),len(h.triples),width,dict(table),flush=True)
    return masses


def calibration():
    (a,b),(c,d)=sectors()
    z,y=a*(a+2*b),c*(c+2*d)
    assert z.bit_length()==817625 and y.bit_length()==163525
    # A common power also lets the two actual grammars be compared without logs.
    assert 186956*z < y<<EXP < 186957*z
    def floor(r):
        x=r.denominator**40<<EXP
        w=(r.numerator+r.denominator)**40
        return (2*(a*b*w+c*d*x),z*w+y*x)
    assert envelope(LOW,80)[1]<=FIRST and envelope(HIGH,80)[0]>=LAST
    l,m=floor(FIRST)
    h,n=floor(LAST)
    assert l<m*(CUT-SAFETY-HEAT-F(1,4)) and h>n*(CUT+SAFETY+HEAT+F(1,4))
    assert BATCHES==ceil((F(1,200)/SAFETY)**2)
    # Even perfect switching on a complete layer at depths nine and ten
    # fails to give half a unit of separation.
    for j in (9,10):
        # enclose the leaf odds by rounding after each iteration
        levels=[(F(1),F(1))]
        for i in range(j):
            levels.append(envelope(F(1),i+1))
        lo=min(levels[-1][0],levels[-2][0])
        hi=max(levels[-1][1],levels[-2][1])
        assert 1/(1+2*lo)-1/(1+2*hi)<F(1,2)
    print("forced,free,low,high,net",2*c*d/y,2*a*b/z,l/m,h/n,
          min(float(CUT)-l/m,h/n-float(CUT))-.25-float(HEAT))
    base=probe(nx.cycle_graph(3),0,F(3,4),F(1,128))
    for cls in (Fan,ShortPaths):
        job=cls(base,40,EXP)
        print(cls.__name__,base.amplifier,job.size(),job.triangles().bit_length(),
              job.inventory()['pivots'].bit_length(),flush=True)


def distance():
    two_ends()
    for depth in [8,9]:
        g,touched=layers(depth,1)
        adj={v:set(g[v]) for v in g}
        if depth==8:
            insist_failure("within eight",lambda: local_interval(adj,(0,1),touched))
        else:
            lo,hi=local_interval(adj,(0,1),touched)
            print("depth 9 common interval",lo,hi)
    # A true short graph with a contact-free degree-six ball and many
    # reachable contacts. Repeating every remote touch leaves the bound intact.
    g=nx.complete_bipartite_graph(6,6)
    g.remove_edge(0,6)
    g.add_edges_from(zip(range(12,21),range(13,22)))
    g.add_edge(6,12)
    g.add_edges_from(zip(range(21,31),range(22,32)))
    g=nx.relabel_nodes(g,{1:7,7:1})
    for repeat in (1,2):
        h=ring(g,list(range(21,32))*repeat,[1]*12)
        p=FarContacts(h.triples,9*(h.n+3)+1)
        assert len(p.contacts)==11 and len(p.breaks)==12
        if repeat==1:
            original=p.interval
        assert p.interval==original
    print("same without 4^12 boundary enumeration",original,flush=True)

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
    for serial in (False,True):
        depth,cut,mult=80,CUT,BATCHES
        a,b=F(1,2),F(1)
        log=Counter()
        def challenge(job,n):
            nonlocal a,b
            p=job.base
            assert n==trials*mult and p.amplifier%2==0 and p.amplifier>=depth
            assert F(109,100)**(p.amplifier-depth)*tau/8>F(1,200)
            leaves=5**p.amplifier
            edges=5*((leaves-1)//4)+leaves*(p.graph.size()+p.field.size+sum(p.field.sides)+1)
            assert job.triangles()==976561+781250+40*(1+edges)+(3*EXP if serial else 1+(1<<EXP))
            assert job.serial==serial
            if serial:
                sites=486*job.triangles()
                N=76*((3*sites+8)//6)
                assert job.inventory()['bundles']==N
                assert job.inventory()['pivots']==N*(7*(2*N+31)+6)//2
            q=totals(len(p.graph),tuple(sorted(p.graph.edges())),p.root)
            threshold=(a+b)/2
            lo,hi=envelope(q*p.field.ratio,p.amplifier)
            if q<=threshold-tau:
                assert hi<=FIRST
                reply=True
            elif q>=threshold+tau:
                assert lo>=LAST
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
            return ceil(cut*n)-int(reply)
        y=estimate(g,eps,delta,challenge,serial=serial)
        assert log['decisions']==3*m*levels and abs(z-y)<eps*z
        assert log['draws']==trials*mult*log['decisions']
        out.append(y)
        print(len(g),serial,z,float(y),dict(log),flush=True)
    assert out[0]==out[1]


if __name__=="__main__":
    calibration()
    distance()
    for d in (1,8,9):
        assert trial(d,1,[3],1)==trial(d,1,[1,1],1)
    assert trial(1,5,[7],1)==trial(1,5,[1,1,1],1)
    for g in (nx.complete_graph(7),nx.complete_bipartite_graph(6,6),
              nx.disjoint_union(nx.complete_graph(7),nx.complete_graph(7))):
        insertion(g)
