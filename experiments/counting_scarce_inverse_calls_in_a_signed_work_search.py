"""Fresh signed-work verification with limited inverse slots.

The dense tests construct columns of gates. Query costs are the number
of applications of those gates, not the cost of tabulating the matrix.
"""
from itertools import product
from math import sqrt, pi

import numpy as np

from training_without_inverting_a_mixer_that_relabels_its_work import (
    File, Forward, Oracle, close, norm, unit, seed
)


def transfer(d,b):
    p=1/d
    q=1-p
    return q**(b/2)*np.array([[q,-sqrt(b*p*q)],
                                [sqrt(b*p),(1-b*p)/sqrt(q)]])


def evolve(d,b,t):
    mat=transfer(d,b)
    u=sqrt(b/d)
    assert np.linalg.norm(mat,2)<=1+1e-11
    x,y=np.linalg.matrix_power(mat,t)[:,0]
    if t*u<=1/16:
        assert x>=1-2*t*u and y>=t*u/2
    return y*y,1-x*x-y*y


def signed_columns(oracle):
    """One forward slot on every basis address followed by a reverse test."""
    d=oracle.d
    blank=oracle.lift(np.eye(d)[0])[:,0]
    A=Oracle(oracle.data,d,0).forward(oracle.lift(np.eye(d)[0]))[:,0]
    B=Oracle(oracle.data,d,None).forward(oracle.lift(np.eye(d)[0]))[:,0]
    out=[]
    close(np.vdot(A,B),0)
    for i in range(d):
        v=oracle.ask(oracle.lift(np.eye(d)[i]))
        ok=oracle.data.verify(v).sum()
        hit=int(round(ok))
        close(ok,hit)
        # Remove the known word, keeping the unknown work column.
        w=A if hit else B
        work=w.conj()@v
        close(v,np.outer(w,work))
        # This is needed on the chosen address only at run time.
        returned=oracle.inverse(np.outer(w,work))
        close(returned,np.outer(blank,np.eye(d)[i]))
        out.append((hit,work))
    close(np.array([a for a,_ in out]),np.eye(d)[oracle.mark])
    return out


def reversed_columns(oracle):
    """Check unknown pair basis inputs and the single forward restoration."""
    d=oracle.d
    gs=oracle.data.good.astype(complex)
    # The accepted target has a known inverse under each word operation.
    trial=np.outer(gs,np.eye(d)[0])
    A=Oracle(oracle.data,d,0).inverse(trial)[:,0]
    B=Oracle(oracle.data,d,None).inverse(trial)[:,0]
    close(np.vdot(A,B),0)
    columns=[]
    basis=[]
    bell=np.eye(d)/sqrt(d)
    for i,t in enumerate(oracle.U.T):
        v=oracle.inverse(np.outer(gs,t))
        hit=int(round(norm(A.conj()@v)))
        w=A if hit else B
        work=w.conj()@v
        close(v,np.outer(w,np.eye(d)[i]))
        close(work,np.eye(d)[i])
        close(oracle.ask(v),np.outer(gs,t))
        # The second half of the entangled pair is never queried.
        pair=np.outer(t,t.conj())
        basis.append(pair)
        close(np.vdot(bell,pair),1/sqrt(d))
        columns.append((hit,t.conj()))
        if hit:
            close(oracle.final(work),1.)
    close(sum(basis)/sqrt(d),bell)
    close(np.array([a for a,_ in columns]),np.eye(d)[oracle.mark])
    # Check the coherent combination returned into an inverse slot.
    whole=np.stack([oracle.inverse(np.outer(gs,v))
                    for v in bell.T],axis=-1)
    hits=np.einsum("w,wab->ab",A.conj(),whole)
    close(hits,np.outer(np.eye(d)[oracle.mark],oracle.U[:,oracle.mark].conj())/sqrt(d))
    return columns


def exterior():
    from itertools import combinations
    rng=np.random.default_rng(827)
    n=0
    for d in (2,4,8):
        for t in range(1,d):
            subsets=list(combinations(range(d),t))
            U=unit(rng,d)
            # Matrix of U dagger on the exterior power. Mixture of inputs
            # is prepared by sampling an original computational subset.
            mat=np.array([[np.linalg.det(U.conj().T[np.ix_(S,T)])
                           for T in subsets] for S in subsets])
            close(mat@mat.conj().T,np.eye(len(mat)))
            for j in range(d):
                success=sum(norm(row)*(1 if j in S else 1/(d-t))
                            for row,S in zip(mat,subsets))/len(mat)
                close(success,(t+1)/d)
                n+=1
    print("inverse-only tests",n)


def audit_batch(oracle,b,reverse):
    d=oracle.d
    j=oracle.mark
    h=np.full(d,1/sqrt(d))
    p=1/d
    q=1-p
    columns=reversed_columns(oracle) if reverse else signed_columns(oracle)
    addresses=list(product(range(d),repeat=b))
    enc=np.zeros((len(addresses),d+1))
    for row,S in enumerate(addresses):
        enc[row,0]=sqrt(q)*p**(b/2)
        for slot in S:
            enc[row,1:]+=(np.eye(d)[slot]-p)*p**((b-1)/2)/sqrt(b)
    accepted=np.eye(d+1)
    accepted[0,0]=q
    accepted[1:,1:]-=np.outer(h,h)
    close(enc.T@enc,accepted)
    # Keep both input directions coherent. The ordinary label register
    # and the actual outgoing work are distinct even for repeated inputs.
    residual_shape=(d,d)*(b-1)
    saved=np.zeros((2,d+1)+residual_shape,complex)
    collisions=0
    order_fail=0.
    for row,S in enumerate(addresses):
        hits=[k for k,i in enumerate(S) if columns[i][0]]
        if len(hits)>1:
            collisions+=1
            continue
        # Delete at index a, keeping the order of all other positions.
        a=hits[0] if hits else b-1
        rest=S[:a]+S[a+1:]
        # Inverse removes the selected work as tested by signed_columns.
        # If hit, keep the label and project the position onto uniform.
        # If miss, project the returned label onto uniform.
        out=S[a]+1 if hits else 0
        scale=1/sqrt(b) if hits else 1/sqrt(d)
        kept=np.ones(1,complex)
        for i in rest:
            kept=np.kron(kept,np.outer(np.eye(d)[i],columns[i][1]).ravel())
        for col,k in enumerate((0,j+1)):
            saved[col,out]+=scale*enc[row,k]*kept.reshape(residual_shape)
        if hits:
            order_fail+=(1-1/b)*enc[row,0]**2
    # Test the entire garbage as a tensor product, not just its norm.
    one=np.array([w*(not bit) for bit,w in columns])/sqrt(d-1)
    expected=np.ones(1,complex)
    for _ in range(b-1):
        expected=np.kron(expected,one.ravel())
    outmat=transfer(d,b)
    for col in range(2):
        for i,v in enumerate(saved[col]):
            amplitude={0:outmat[0,col],j+1:outmat[1,col]}.get(i,0.)
            close(v.ravel(),amplitude*expected)
    x,y=1.,0.
    for t in range(1,5):
        real=x*saved[0]+y*saved[1]
        x,y=outmat@np.array([x,y])
        close(norm(real),x*x+y*y)
        close(oracle.final(np.eye(d)[j]*y),evolve(d,b,t)[0])
    # A measured insertion index followed by the same uniform projection
    # would not add the b hit histories coherently.
    close(order_fail,(1-1/b)*outmat[1,0]**2)
    return collisions


def batches():
    rng=np.random.default_rng(174876)
    cases=collisions=0
    for side in (0,1):
        data=File(1,side)
        for d in (2,4,8):
            for mark in range(d):
                phase=np.exp(2j*pi*rng.random(d))
                for U in (np.diag(phase),unit(rng,d),np.eye(d)[:,rng.permutation(d)]):
                    oracle=Forward(data,mark,U)
                    # Inspection of the mark equality in a public netlist.
                    close(oracle.final(np.eye(d)[oracle.base.j]),1)
                    for b in range(1,min(3,d)+1):
                        for reverse in (False,True):
                            collisions+=audit_batch(oracle,b,reverse)
                            cases+=1
    print("signed batch matrices",cases,"multiple-hit tuples rejected",collisions)
    for b in (1,4,16,64,256,1024):
        d=2**20
        t=round(pi/4*sqrt(d/b))
        y2,rejected=evolve(d,b,t)
        print("forwards",b*t,"inverse",t,"hit",round(y2,9),
              "discarded",round(rejected,9))


def spectrum(d,signs,gates,mark):
    """Purify a controlled query with a bypass. Both the plain and
    signed relative eigenvalues are available. Keep all repeated visits."""
    from collections import defaultdict
    n=gates[0].shape[0]
    signed=np.ones(n)
    ids=np.r_[[-1,-1],np.repeat(np.arange(d),2)]
    if mark is not None:
        signed[3+2*mark]=-1
    zero=(0,)*d
    layers=[{zero:gates[0][:,0]}]
    flow=[]
    def squared():
        return sum(norm(x) for x in layers[-1].values())
    lookup=np.arange(len(ids))
    for s,G in zip(signs,gates[1:]):
        f=np.zeros(d)
        nxt=defaultdict(lambda: np.zeros(n,complex))
        for c,v in layers[-1].items():
            for label in range(-1,d):
                k=list(c)
                ix=lookup[ids==label]
                if label>=0:
                    k[label]+=s
                    if (k[label]==0)!=(c[label]==0):
                        f[label]+=norm(v[ix])
                nxt[tuple(k)][ix]+=signed[ix]*v[ix]
        layers.append({k:G@v for k,v in nxt.items()})
        close(squared(),1)
        flow.append(f)
    # Sum all phase tables at a modulus one larger than the total
    # number of slots. Each exponent ranges from -R to Q.
    m=len(signs)+1
    omega=np.exp(2j*pi*np.arange(m)/m)
    z=omega[np.array(list(product(range(m),repeat=d)))]
    diag=np.c_[np.ones((len(z),2)),z[:,ids[2:]]]
    v=np.broadcast_to(layers[0][zero],(len(z),n))
    for s,G in zip(signs,gates[1:]):
        v=((diag if s==1 else diag.conj())*v*signed)@G.T
    table=np.array(list(layers[-1].values()))
    close(v.T@v.conj()/len(z),table.T@table.conj())
    return layers,np.array(flow)


def charge():
    rng=np.random.default_rng(1039)
    counts=0
    slots=0
    fired=0
    d=3
    for t in range(1,6):
        n=2*d+2
        for signs in product((1,-1),repeat=t):
            Q=signs.count(1)
            R=t-Q
            gates=[unit(rng,n) for _ in range(t+1)]
            empty,flow=spectrum(d,signs,gates,None)
            assert flow.sum()<=t+1e-11
            for j in range(d):
                marked,paid=spectrum(d,signs,gates,j)
                costs=[]
                mass=[]
                for h,(e,l) in enumerate(zip(empty,marked)):
                    assert set(e)==set(l)
                    exposed=sum(norm(v) for k,v in l.items() if k[j])
                    delta=1-sum(np.vdot(e[k],v).real for k,v in l.items() if not k[j])
                    assert exposed<=2*delta+1e-11
                    mass.append(sum(int(np.sign(k[j]))*norm(v)
                                    for k,v in l.items()))
                    costs.append(delta)
                    if h:
                        s=signs[h-1]
                        close(mass[h]-mass[h-1],s*paid[h-1,j])
                        jump=abs(costs[-1]-costs[-2])
                        assert jump**2<=flow[h-1,j]*paid[h-1,j]+1e-11
                        if s<0 and jump>1e-6:
                            fired+=1
                        slots+=1
                    if Q*R==0:
                        for k,v in l.items():
                            if not k[j]:
                                close(e[k],v)
                D=max(costs)
                budget=2+8*min(Q,R)
                E=flow[:,j].sum()
                assert paid[:,j].sum()<=budget*D+1e-11
                assert D<=budget*E+1e-11
                def guess(st):
                    # Group the bypass outputs with label zero.
                    ids=np.r_[[0,0],np.repeat(np.arange(d),2)]
                    return sum(norm(x[ids==j]) for x in st[-1].values())
                assert guess(marked)<=2*guess(empty)+4*D+1e-11
                counts+=1
    print("trajectories",counts,"boundary checks",slots,"inverse changes",fired)
    assert fired>0


def asymptotic():
    for k in range(1,27):
        d=2**k
        for q0 in range(k+1):
            for r0 in range(q0+1):
                Q,R=2**q0,2**r0
                t=min(R,int(sqrt(d)/16))
                rate=min(1,Q*R/d)
                if t==0:
                    assert 1/d>=rate/8192
                    continue
                b=min(Q//t,d//(256*t*t))
                assert 1<=b and b*t<=Q
                prob,_=evolve(d,b,t)
                assert prob>=rate/8192
    # In the reverse orientation reserve the final inverse before
    # interchanging Q and R. The same grid then applies.


if __name__=="__main__":
    batches()
    exterior()
    charge()
    asymptotic()
