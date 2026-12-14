"""Separate the geometric partner cut from the cost of actual product lifts."""
from interleaving_polar_components_with_crossing_affine_equations import one
from removing_a_global_quadratic_before_local_guard_recovery import (
    candidates,join,ordered,polar,recover,values)
from acquiring_an_order_before_mixed_affine_readouts import multiply
from combining_supplied_guard_orders_without_interleaving import layout
from random import Random
from repairing_private_pairs_on_a_common_quadratic_space import mixed


def adverse(t):
    n=6*t+1
    M={8<<(6*j) for j in range(1,t)}
    q=multiply({2},M)^{64}
    F=[f for j in range(t) for f in one(j)]
    F[0]=multiply({2},{1}|M)
    F[1]^=q
    F+=[multiply({0,2},{1<<(n-1)}|M),q]
    P=[polar(f) for f in F]
    original=(1<<1)|(1<<(len(P)-1))
    trials=list(candidates(n,P,[]))
    assert original not in {m for m,_,_ in trials}
    log=[]
    R,C,Q,W=recover(n,F,bound=2,log=log)
    mask=log[0][4]
    assert mask==original|1|(1<<(len(P)-2))
    assert len(Q)==3 and len(C)==t and len(C[0][0])==5
    x=ordered(n,W,Q,Random(7).getrandbits)
    assert x is not None and not values(F,x)
    print("changed",n,original,mask,len(C),len(Q),x,flush=True)


def nonlocal_tails():
    # Both rows lost at local intersection leave all six normals.
    F=one(0)+one(1)
    F[1]^={64}
    F[5]^={1}
    log=[]
    R,C,Q=join(12,F,[polar(f) for f in F],[],2,log)
    assert Q==[F[1],F[5]] and len(R)==6
    W=layout(12,R,C)
    x=ordered(12,W,Q,Random(7).getrandbits)
    assert x is not None and not values(F,x)
    print("tails",x,len(Q),log,flush=True)


def small():
    rng=Random(64536)
    counts=[0]*4
    def rand(X):
        return {x for x in X if rng.randrange(2)}
    def line(U):
        return rand([0]+U)
    for k in range(100):
        n=8
        U=[1<<i for i in range(n)]
        F=[]
        for offset in (0,4):
            B=U[offset:offset+4]
            for j,a in enumerate(B[:-1]):
                g={a}|rand([0])
                h={B[j+1]}|line(B[j+2:])
                F.append(multiply(g,h))
        if k%13==0:
            F.append({0})
        elif k%5==0:
            F.extend([g^{0},h^{0}])
        else:
            F.extend(line(U) for _ in range(k%4))
        q=multiply(line(U),line(U)) if k%2 else rand(
            [a|b for i,a in enumerate(U) for b in U[:i]])
        F=mixed(n,F+[q^line(U)],k+17)
        hits=[x for x in range(256) if not values(F,x)]
        log=[]
        out=recover(n,F,bound=1,log=log)
        if out is None:
            assert not hits and log==[("contradiction",)]
            counts[0]+=1
            continue
        R,_,Q,W=out
        assert [x for x in range(256) if not values(R+Q,x)]==hits
        x=ordered(n,W,Q,rng.getrandbits)
        counts[1+bool(hits)]+=1
        if x is not None:
            assert x in hits
            counts[3]+=1
    print("contradiction, ordered negative, positive, verified",counts,flush=True)


if __name__=="__main__":
    nonlocal_tails()
    for t in (4,7):
        adverse(t)
    small()
