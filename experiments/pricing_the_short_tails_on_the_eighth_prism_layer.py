"""Smallest copy count and tail budget for the fixed two-envelope test."""
from fractions import Fraction as F
from math import ceil

import networkx as nx

from keeping_the_paths_away_from_the_prism_marker import (
    Comparison,earlier,sectors,signed,system)
from check_the_margin_at_six_prism_contacts_by_direct_elimination import (
    envelope,incidence,totals)

SHARED=327056
COST=5*SHARED+6
ALPHA=F(1000000,1063817)
BETA=F(1000000,1733908)
CUT=F(352467,10**6)
ERROR=F(1,4)+F(1,10**6)
MARGIN=F(14,10**7)
BATCHES=12755103


def profile(T,m,a,b):
    x,y=T*ALPHA**m,T*BETA**m
    return (a+x*b)/(1+x),(a+y*b)/(1+y)


def bound():
    (a,b),(c,d)=sectors()
    s,t=a*(a+2*b),c*(c+2*d)
    def truncate(u,v):
        p=(u*10**12)//v
        return F(p,10**12),F(p+1,10**12)
    pl,pu=truncate(2*a*b,s)
    ql,qu=truncate(2*c*d,t)
    lo,hi=truncate(t<<654114,s)
    assert 0<lo<hi<23370 and 0<ql<qu<pl<pu<1
    # At the optimum over positive T, x*y=1.
    r=(ALPHA/BETA)**17
    delta=pu-ql
    assert delta*(r-1)/(r+1)<F(1,2)
    # Every factor with at most 1635285 paid triangles has T < 23370.
    ceiling=23370
    assert ceiling**2*(ALPHA*BETA)**35<1
    for m in range(35,40):
        x,y=profile(ceiling,m,pu,ql)
        assert y-x<F(1,2)
    x=ceiling*ALPHA**40
    assert delta*x/(1+x)<F(1,2)
    # With one more paid triangle use a final factor of five and 327056 factors of four.
    low=profile(lo*5/4,35,pu,qu)[0]
    high=profile(hi*5/4,35,pl,ql)[1]
    assert low+ERROR+MARGIN<CUT<high-ERROR-MARGIN
    assert (BATCHES-1)*MARGIN**2<F(1,200)**2<=BATCHES*MARGIN**2
    assert (COST-1)*2==654114*5
    print("tails, copies, thresholds, minimum net",COST,35,float(low),float(high),
          float(min(CUT-low,high-CUT)-ERROR))


class Shortest(Comparison):
    def triangles(self):
        return COST+976561+781250+35*(1+self.size()[1])

    def program(self,inverted):
        h=system(*self.signal(),[3]*SHARED+[4],copies=35)
        assert h.n==3*self.triangles()
        return signed(h,inverted).program


def estimate(g,eps,delta,ask):
    def compare(plan,trials):
        job=Shortest(plan.base,35,SHARED+1)
        n=trials*BATCHES
        hits=ask(job,n)
        if not 0<=hits<=n:
            raise ValueError("invalid hit count")
        return trials if CUT.denominator*hits<CUT.numerator*n else 0
    return earlier(g,eps,delta,compare,error=F(1,4))


def controller():
    # Take the separated side of every actual threshold test. In the
    # ambiguous band either legal reply is permitted.
    calls=0
    def replay(job,n):
        nonlocal calls
        calls+=1
        assert n==260000*BATCHES and job.triangles()==COST+1757811+35*(1+job.size()[1])
        p=job.base
        q=totals(len(p.graph),tuple(sorted(p.graph.edges())),p.root)
        _,upper=envelope(q*p.field.ratio,p.amplifier)
        return ceil(CUT*n)-int(upper<=1/ALPHA-1)
    actual=estimate(nx.complete_graph(7),F(1,5),F(1,10),replay)
    assert calls==546 and abs(actual-8)<F(8,5)
    print(calls,float(actual))


if __name__=="__main__":
    bound()
    controller()
    g=nx.cycle_graph(3)
    for k in [1,2,3]:
        h=system(g,0,[3]*k+[4],depth=1,arity=1,copies=1)
        w,_=incidence(h)
        assert sum(v for i,v in w.items() if i[0])==9*4**k*5
        assert sum(v for i,v in w.items() if not i[0])==32
        print(k+1,len(h.triples),w.total())
