"""Given the rejoined positive drawing, test its three-arc functional.

Each successful return specifies every arc. Failure at a finite cap is a
decline, except on exhaustion over the whole first-visit chart.
"""
from itertools import combinations,product
from sweeping_the_first_chord_visits_for_a_prescribed_arc import f,rotations


def impulses(P,start,form,r=1):
    # form is a list of arcs with multiplicities summing to zero modulo 3.
    assert len(form)%3==0
    for side,t,T,good,X in rotations(P,start):
        row=f.total(*(X[j] for j in form))
        last=[None]*len(P)
        for u,i,v in T:
            last[i]=f.plus(X[u],X[v][::-1])
        for S in combinations(range(len(P)),r):
            if r==1 and not (good>>S[0]&1):
                continue
            for suffix in product((1,2),repeat=r-1):
                a=(1,*suffix)
                z=f.total(*(f.L(j,v) for j,v in zip(S,a)))
                d=f.value(row,z)
                if not d or any(f.value(last[i],z) for i in S):
                    continue
                yield (side,t,S,a),{j:f.value(q,z)*d%3 for j,q in X.items()}


def sum3(P,e,g,h,v,log=None,r=2):
    if not v:
        return {k:0 for p in P for k in p}
    for m in range(1,min(r,len(P))+1):
        for event,X in impulses(P,g,[e,g,h],m):
            offset=(X[g]+X[h])%3
            Y={j:(x+offset)*v%3 for j,x in X.items()}
            assert Y[e]==v and (Y[g]+Y[h])%3==0
            assert all((Y[a]+Y[b]-Y[c]-Y[d])%3==0 and
                       (Y[a]==Y[b] or Y[c]==Y[d]) for a,b,c,d in P)
            if log is not None:
                log.append((len(P),e,g,h,event,Y[g],Y[h]))
            return Y
    if r>=len(P) and next(rotations(P,g),None):
        return False
    return None
