"""After rejoining, solve the directed cycle with steps 1 and 2.

A linear functional can be sampled on interval indicators and, if allowed
by the length, on a ramp. No vertex numbers or starting wire are assumed.
"""
from collections import Counter

from reading_a_ternary_arc_when_two_negative_links_cancel import read as acquire
from testing_the_sum_of_three_rejoined_ternary_arcs import sum3
from testing_two_first_visits_on_a_single_tour import simple,visits


def cycle(P):
    n=len(P)
    if n<5 or not simple(P):
        return
    head={x:i for i,p in enumerate(P) for x in p[:2]}
    out=[{head[j]:j for j in p[2:]} for p in P]
    succ=[]
    for i in range(n):
        x,y=out[i]
        z=[a for a,b in ((x,y),(y,x)) if b in out[a]]
        if len(z)!=1:
            return
        succ.append(z[0])
    order=[0]
    while len(order)<n:
        order.append(succ[order[-1]])
    if len(set(order))!=n or succ[order[-1]]!=0:
        return
    if any(set(out[v])!={succ[v],succ[succ[v]]} for v in order):
        return
    return [(out[v][succ[v]],out[v][succ[succ[v]]]) for v in order]


def linear(P,row,log=None):
    """Find value one for a translation-invariant row supplied as a dictionary."""
    if sum(row.values())%3:
        raise ValueError("the row must kill translation")
    D=cycle(P)
    if D is None:
        return None
    assert set(row)<={i for a in D for i in a}
    n=len(P)
    A=[row.get(a,0) for a,b in D]
    B=[row.get(b,0) for a,b in D]
    coeff=[(y-x-A[(i+1)%n])%3 for i,(x,y) in enumerate(zip(A,B))]
    pos=next((i for i,t in enumerate(coeff) if t),None)
    if pos is not None:
        # Difference of the two block indicators is the unit vector at pos.
        blocks=[{pos,(pos+1)%n,(pos+2)%n},{(pos+1)%n,(pos+2)%n}]
        support=next(J for J in blocks if sum(coeff[i] for i in J)%3)
        b=[int(i in support) for i in range(n)]
        T=0
        event=("interval",sorted(support))
    elif sum(A)%3 and n%3==0:
        b=[i%3 for i in range(n)]
        T=1
        event=("ramp",n)
    else:
        if log is not None:
            log.append(("constant",n,sum(A)%3))
        return False
    X={}
    for i,(p,q) in enumerate(D):
        X[p]=(T-b[i]-b[i-1])%3
        X[q]=b[i]
    r=sum(X[i]*c for i,c in row.items())%3
    assert r and all((X[p]+X[q]-X[j]-X[k])%3==0 and
                     (X[p]==X[q] or X[j]==X[k]) for p,q,j,k in P)
    if log is not None:
        log.append(event)
    return {i:r*x%3 for i,x in X.items()}


def decide(P,e,g,h,v,log=None):
    if not v:
        return {i:0 for p in P for i in p}
    X=linear(P,Counter((e,g,h)),log)
    if X:
        t=X[g]+X[h]
        return {i:(x+t)*v%3 for i,x in X.items()}
    if X is False:
        return False
    W=sum3(P,e,g,h,v,log)
    if W is None and len(P)<=13 and simple(P) and visits(P,g):
        # Uses the exact span comparison in the companion C++ census.
        return False
    return W


def read(C,literal,log=None):
    return acquire(C,literal,log,backend=decide)


def manifest(n):
    A=[e for i in range(n) for e in (2*((i-1)%n),2*((i-2)%n)+1)]
    return A,0,1,2*n-1
