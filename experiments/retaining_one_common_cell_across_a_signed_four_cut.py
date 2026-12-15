"""Sharper layout bound by directed tour suppression across four-edge cuts."""
from itertools import combinations
from random import Random

from turning_a_ternary_response_tree_into_a_physical_layout import (
    restrict, labels, replace, reroot, widths, tree)


def shore(E,n,t):
    # t outbound arcs and t inbound arcs. Smaller cuts are tested first.
    if t==2 and n<=3:
        return
    outgoing=[[] for _ in range(n)]
    for j,(x,y,a) in enumerate(E):
        outgoing[x].append((j,y))
    for J in combinations(range(len(E)),t):
        tails=list(dict.fromkeys(E[j][0] for j in J))
        # Both deleted arcs can leave the very same vertex, whose closure
        # alone may then be trivial even though a larger shore exists.
        for extra in (range(n) if len(tails)<t else tails[:1]):
            Q=tails.copy()
            if extra not in Q:
                Q.append(extra)
            X=set(Q)
            for i in Q:
                for h,y in outgoing[i]:
                    if h not in J and y not in X:
                        X.add(y)
                        Q.append(y)
            if t<=len(X)<=n-t:
                assert sum(x in X and y not in X for x,y,_ in E)==t
                return X


def tour(E,n):
    A=[[] for _ in range(n)]
    for i,(u,v,a) in enumerate(E):
        A[u].append(i)
    stack=[0]
    trail=[]
    while stack:
        v=E[stack[-1]][1]
        if A[v]:
            stack.append(A[v].pop())
        else:
            trail.append(stack.pop())
    J=trail[:-1][::-1]
    assert sorted(J)==list(range(len(E)))
    assert all(E[a][1]==E[b][0] for a,b in zip(J,J[1:]+J[:1]))
    return J


def render(E,T,hist):
    n=len(E)//2
    w=widths(E,T)[1]
    for t in (1,2):
        X=shore(E,n,t)
        if X:
            break
    else:
        hist[0]+=1
        assert widths(E,T)[0]<=max(4,8*w)
        return T
    hist[t]+=1
    J=tour(E,n)
    Y=set(range(n))-X

    def side(kept):
        # Choose a vertex in both omitted runs, one visit on each.
        starts=[i for i,e in enumerate(J) if E[e][0] not in kept
                and E[J[i-1]][0] in kept]
        assert len(starts)==t
        if t==2:
            runs=[]
            for i in starts:
                r=set()
                while (u:=E[J[i]][0]) not in kept:
                    r.add(u)
                    i=(i+1)%(2*n)
                runs.append(r)
            v=min(runs[0]&runs[1])
            kept=kept|{v}
        else:
            v=E[J[starts[0]-1]][0]
        P=sorted(kept)
        rho={u:j for j,u in enumerate(P)}
        F=[]
        for i,e in enumerate(J):
            u,z,a=E[e]
            if u not in kept:
                continue
            while z not in kept:
                i=(i+1)%(2*n)
                _,z,b=E[J[i]]
                a=a*b%3
            F.append((rho[u],rho[z],a))
        assert len(F)==2*len(P)<len(E)
        L=labels(restrict(T,kept),rho)
        assert widths(F,L)[1]<=w
        R=labels(render(F,L,hist),P)
        return R,v

    A,u=side(X)
    B,v=side(Y)
    if t==1:
        R=replace(A,u,(u,reroot(B,v)))
    else:
        # Reroot on the retained common vertex. Omit it from both trees.
        R=reroot(A,u)[1],reroot(B,v)[1]
    assert widths(E,R)[0]<=max(4,8*w)
    return R


def run():
    rng=Random(353)
    hist=[0,0,0]
    for n in range(3,17):
        for _ in range(32):
            p=list(range(n))
            rng.shuffle(p)
            E=[(i,j,rng.choice((1,2))) for i in range(n) for j in ((i+1)%n,p[i])]
            rng.shuffle(p)
            T=tree(p)
            render(E,T,hist)
    print("calls",hist)
    for n in (8,16,32):
        E=[(i,(i+1)%n,a) for i in range(n) for a in (1,2)]
        T=tree(list(range(n)))
        h=[0,0,0]
        R=render(E,T,h)
        assert widths(E,R)[0]==4
        print("double",n,h,widths(E,T),widths(E,R))


if __name__=="__main__":
    run()
