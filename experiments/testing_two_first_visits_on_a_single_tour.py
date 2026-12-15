"""Use two nonzero first-arrival residuals. Exact to twelve simple cells.

The size cutoff for a negative answer uses the accompanying exhaustive test.
"""
from itertools import combinations
from sweeping_the_first_chord_visits_for_a_prescribed_arc import (
    f, acquire, rotations, visits, sweep)


def simple(P):
    tail={e:i for i,ports in enumerate(P) for e in ports[2:]}
    pairs={tuple(sorted((i,tail[e]))) for i,ports in enumerate(P) for e in ports[:2]}
    return len(pairs)==2*len(P) and all(a!=b for a,b in pairs)


def two(P,e,g,v,log=None,limit=None):
    W=sweep(P,e,g,v,log)
    if W is not None:
        return W
    if not visits(P,g):
        return None
    for side,t,T,_,X in rotations(P,g):
        last=[None]*len(P)
        for i,k,j in T:
            last[k]=f.plus(X[i],X[j][::-1])
        target=f.plus(X[e],X[g][::-1])
        for a,b in combinations(range(len(P)),2):
            for s in (1,2):
                h=f.plus(f.L(a),f.L(b,s))
                if f.value(last[a],h) or f.value(last[b],h):
                    continue
                res=f.value(target,h)
                if res:
                    Y={j:v*res*f.value(h,f.plus(r,X[g][::-1]))%3 for j,r in X.items()}
                    assert Y[g]==0 and Y[e]==v
                    assert all((Y[x]+Y[y]-Y[z]-Y[w])%3==0 and
                               (Y[x]==Y[y] or Y[z]==Y[w]) for x,y,z,w in P)
                    if log is not None:
                        log.append(("two",len(P),side,t,a,b,s))
                    return Y
    if len(P)<=12 and simple(P):
        if log is not None:
            log.append(("exhausted",len(P)))
        return False
    return None


def read(C,literal,log=None):
    return acquire(C,literal,log,backend=two)
