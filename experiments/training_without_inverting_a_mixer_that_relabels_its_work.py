"""Training with a forward oracle on the actual signed verifier.

Direct controlled paths and all fourth-root phases are compared. Larger
registers are used for the pure permutation and inverse controls.
"""
from itertools import permutations, product
from math import asin, pi, sin, sqrt

import numpy as np
from counting_early_verifier_queries_for_a_single_report_phase import (
    File, Oracle, seed, close, TOL
)


def norm(v):
    return float(np.vdot(v,v).real)


def unit(rng,n):
    q,r = np.linalg.qr(rng.normal(size=(n,n))+1j*rng.normal(size=(n,n)))
    return q*np.sign(r.diagonal().real)


class Forward:
    def __init__(self,data,mark,U):
        self.data = data
        self.mark = mark
        self.n = len(data.words)
        self.U = U
        self.d = len(U)
        self.base = Oracle(data,self.d,mark)

    def ask(self,x):
        return self.base.forward(x)@self.U.T

    def inverse(self,x):
        return self.base.inverse(x@self.U.conj())

    def lift(self,v):
        return np.outer(self.data.target,v)/sqrt(self.n)

    def final(self,v):
        actual = self.data.verify(self.ask(self.lift(v))).sum()
        close(actual,abs(v[self.mark])**2)
        return actual

    def probes(self,addresses):
        # Both relative eigenvalues. The positive one gives the bare
        # outgoing map once the known word operation is undone.
        b = Oracle(self.data,self.d,None)
        neg = seed(self.data.k)
        pos = neg.reshape(-1,2,4)[:,::-1,:].copy().flatten()
        for m,s in [(neg,-1),(pos,1)]:
            v = np.ones(self.d)/sqrt(self.d)
            phase = v.copy()
            phase[self.mark] *= s
            out = b.inverse(self.ask(np.outer(m,v)))
            close(out,np.outer(m,self.U@phase))
        v = np.eye(self.d)[addresses].sum(0)/sqrt(len(addresses))
        y = self.ask(self.lift(v))
        ok = self.data.good
        close(norm(y[ok]),1/len(addresses))
        # Test the normalized transition and one inverse-powered reflection.
        a = self.inverse(ok[:,None]*y)*sqrt(len(addresses))
        close(a,self.lift(np.eye(self.d)[self.mark]))
        c = self.lift(v).T@a.conj()
        close(norm(c),1)
        y[ok] *= -1
        x = self.inverse(y)
        nxt = v.copy()
        nxt[self.mark] *= -1
        close(x,self.lift(nxt))
        close(self.final(2*v*np.vdot(v,nxt)-nxt),
              sin(3*asin(1/sqrt(len(addresses))))**2)
        # Public inspection of the equality gate.
        close(self.final(np.eye(self.d)[self.mark]),1)

    def sequential(self,addresses):
        # Each slot uses a new ordinary word. A deterministic hit is
        # identified by the signed verifier without reading the output
        # work. On a missed prefix try its next label in the fresh trial.
        early = 0
        found = None
        for cap,j in enumerate(addresses):
            if found is None:
                answer = j
            else:
                answer = found
            before = self.base.calls
            actual = self.final(np.eye(self.d)[answer])
            close(actual,float(self.mark in addresses[:cap+1]))
            assert self.base.calls == before+1 and early<=cap
            if cap+1<len(addresses) and found is None:
                early += 1
                trial = self.ask(self.lift(np.eye(self.d)[j]))
                hit = self.data.verify(trial).sum()
                close(hit,float(self.mark==j))
                if hit>.5:
                    found=j


def actual(side):
    rng = np.random.default_rng(8291+side)
    data = File(1,side)
    count = 0
    for d in [2,4,8,16]:
        for L in ([1,4,16] if d==4 else [1,4]):
            size = d*L
            phases = np.exp(2j*pi*rng.integers(d,size=size)/d)
            blocks = np.concatenate([i*L+rng.permutation(L) for i in range(d)])
            addresses = list(range(0,size,L))
            for U in [np.diag(phases),np.eye(size)[:,blocks]*phases,unit(rng,size),
                      np.eye(size)[:,blocks]]:
                for mark in addresses:
                    call = Forward(data,mark,U)
                    call.probes(addresses)
                    call.sequential(addresses)
                    count += 1
    # Previous one-call rule, without or with a cyclic permutation.
    d=8
    plain = np.full(d,1/sqrt(d))
    for s in [0,1]:
        cyclic = np.roll(np.eye(d),s,axis=0)
        for mark in range(d):
            f = Forward(data,mark,cyclic)
            w = seed(data.k)
            y = Oracle(data,d,None).inverse(f.ask(np.outer(w,plain)))
            v = w.conj()@y
            close(f.final(2*plain*np.vdot(plain,v)-v),(1 if s else 25)/32)
    print("actual",side,count,"plus cyclic controls",2*d)


def paths(d,depth,mark,outgoing,gates):
    """An arbitrary circuit on query, flag and reference. The query
    two word eigenvalues are available on the active branch.
    Index zero of the control bypasses. Sum collisions before squaring.
    """
    start = np.zeros(4*d,complex)
    start[0] = 1
    zero = (0,)*d
    v = {zero:gates[0]@start}
    for op in gates[1:]:
        nxt = {}
        for label,x in v.items():
            a = x.reshape(2,2,d)
            y = np.zeros_like(a)
            y[0] = a[0]
            nxt[label] = nxt.get(label,0)+op@y.ravel()
            for j in range(d):
                y = np.zeros_like(a)
                y[1] = np.outer(a[1,:,j],outgoing[:,j])
                if j==mark:
                    y[1,1] *= -1
                new = list(label)
                new[j] += 1
                code = tuple(new)
                nxt[code] = nxt.get(code,0)+op@y.ravel()
        v = nxt
    assert all(sum(code)<=depth for code in v)
    close(sum(norm(x) for x in v.values()),1.)
    return v


def readout(d=4,depth=3):
    rng=np.random.default_rng(910)
    roots=np.exp(2j*pi*np.arange(d)/d)
    phases=roots[np.array(list(product(range(d),repeat=d)))]
    def test(U,gates):
        empty = paths(d,depth,None,U,gates)
        scores=[]
        upper=[]
        for j in range(d):
            full=paths(d,depth,j,U,gates)
            for label,v in empty.items():
                if label[j]==0:
                    close(v,full[label])
            # Direct controlled circuit for every fixed phase table.
            x = np.broadcast_to(gates[0][:,0],(len(phases),4*d)).copy()
            for gate in gates[1:]:
                a = x.reshape(-1,2,2,d)
                a[:,1] *= phases[:,None,:]
                a[:,1,1,j] *= -1
                a[:,1] = a[:,1]@U.T
                x = a.reshape(-1,4*d)@gate.T
            # Compare full averaged densities, not only guesses.
            co = np.stack(list(full.values()))
            close(x.T@x.conj()/len(x),co.T@co.conj())
            s = norm(x.reshape(-1,d)[:,j])/len(x)
            charge=sum(norm(v) if label[j] else norm(v.reshape(-1,d)[:,j])
                       for label,v in empty.items())
            assert s<=charge+TOL
            scores.append(s)
            upper.append(charge)
        assert sum(upper)<=depth+1+TOL
        return np.mean(scores),np.mean(upper),len(empty)
    for U in [np.eye(d),unit(rng,d)]:
        print("count sectors",test(U,[unit(rng,4*d) for _ in range(depth+1)]))

def recording(perm):
    """One block, including every query of an unused position.
    Input factors (address,table). Output factors (bit,address,table).
    """
    m=len(perm)
    I=np.eye(m)
    p0=np.ones((m,m))/m
    p1=I-p0
    blank=I[:1].T@I[:1]
    active=np.kron(blank,I)
    fresh=np.kron(I-blank,p0)
    touched=np.kron(I-blank,p1)
    route=np.kron(np.eye(2*m),p1)
    actual=np.zeros((2*m,m,m,m))
    generic=np.zeros_like(actual)
    for t in range(m):
        for i in range(m):
            if i==0:
                actual[t,t,i,t]=1
                continue
            dest=perm[i]
            actual[dest+m*(dest==t),t,i,t]=1
            generic[dest,t,i,t]=1
    matrix=actual.reshape(2*m*m,m*m)
    base=generic.reshape(matrix.shape)
    modified=base@fresh+route@matrix@(active+touched)
    eye=np.eye(m*m)
    close(matrix.T@matrix,eye)
    difference=np.linalg.norm(matrix-modified,2)
    assert difference<=sqrt(5/m)+TOL
    losses=np.linalg.eigvalsh(eye-modified.T@modified)
    assert min(losses)>-TOL and max(losses)<=3/m+TOL
    close((np.eye(2*m*m)-route)@modified@(active+touched),0)
    close(route@modified@fresh,0)
    # Hostile control. A fresh special query can return to the
    # unrecorded cell in the actual, untruncated extension.
    leakage=np.linalg.norm((np.eye(2*m*m)-route)@matrix@active,2)
    close(leakage,1/sqrt(m))
    return modified,difference,max(losses)


def completions():
    rng=np.random.default_rng(4004)
    for m in [2,3,4,5,8]:
        tables=list(permutations(range(m))) if m<=5 else [tuple(rng.permutation(m)) for _ in range(8)]
        count={}
        for rho in tables:
            # Exact mean-square disagreement operator over the choice
            # of swapped index conditional on the entire real oracle.
            real=np.eye(2*m)[:,rho]
            total=np.zeros((m,m))
            for swap in range(m):
                pi=list(rho)
                pi[swap],pi[0]=pi[0],pi[swap]
                t=rho[0]
                assert pi[swap]==t
                key=(tuple(pi),t)
                assert key not in count
                count[key]=1
                target=[t]+[y+m*(y==t) for y in pi[1:]]
                ideal=np.eye(2*m)[:,target]
                delta=real-ideal
                total+=delta.T@delta/m
            close(total,np.diag([0]+[2/m]*(m-1)))
        if m<=5:
            assert len(count)==m*len(tables)
        # The single-block norm checks include arbitrary table inputs,
        # even entangled ones, via the operator norm.
        pairs=[recording(pi)[1:] for pi in tables]
        print("block",m,"couplings",len(count),"error and mass loss",
              np.round(np.max(pairs,axis=0),8))


def orbit(d=3,m=3,depth=3):
    """Retain the cell coordinates, all cleanup bits, both word axes
    and a coherent bypass across several arbitrary changes of basis."""
    rng=np.random.default_rng(29004)
    p0=np.ones((m,m))/m
    p1=np.eye(m)-p0
    D=4*d*m
    gates=[unit(rng,D) for _ in range(depth+1)]
    maps=[recording(list(rng.permutation(m)))[0] for _ in range(d)]
    def split(state):
        out={}
        for choice in product(range(2),repeat=d):
            y=state
            for i,h in enumerate(choice):
                y=np.tensordot(p1 if h else p0,y,axes=(1,1+i))
                y=y.swapaxes(0,1) if i==0 else np.moveaxis(y,0,1+i)
            out[choice]=y
        close(sum(map(norm,out.values())),norm(state))
        return out

    def run(mark):
        state=np.ones((1,)+(m,)*d+(1,))/sqrt(m**d)
        state=gates[0][:,0].reshape((-1,)+(1,)*(d+1))*state
        for t,g in enumerate(gates[1:],1):
            v=state.reshape((2,2,d,m)+(m,)*d+(-1,))
            u=np.zeros(v.shape+(2,),complex)
            u[0,...,0]=v[0]
            for i in range(d):
                # Dispatch by block. A real mark changes only position 0,
                # on one of the two word eigenstates.
                x=v[1,:,i].copy()
                if i==mark:
                    x[1,0]*=-1
                a=np.moveaxis(x,(1,2+i),(0,1))
                z=(maps[i]@a.reshape(m*m,-1)).reshape((2,)+a.shape)
                u[1,:,i]=np.moveaxis(z,(0,1,2),(-1,1,2+i))
            state=(g@u.reshape(D,-1)).reshape((D,)+(m,)*d+(-1,))
            assert 1-3*t/m-TOL<=norm(state)<=1+TOL
            for c,y in split(state).items():
                if sum(c)>t:
                    close(norm(y),0)
        return split(state)

    empty=run(None)
    for j in range(d):
        full=run(j)
        for c in empty:
            if not c[j]:
                close(empty[c],full[c])
    print("verified all unvisited sectors",d,m,depth,
          "remaining mass",sum(map(norm,empty.values())))


def relabel_control(side,d):
    """Grant the additional image y. Apply Holman et al. Thm 2 with
    the abort measurement at every iteration. The diagnostic builds
    the positive eigenstate restriction as a dense oracle matrix.
    """
    data=File(1,side)
    pos=seed(data.k).reshape(-1,2,4)[:,::-1,:].copy().flatten()
    rng=np.random.default_rng(1829+side)
    pi=rng.permutation(d)
    j=1
    y=pi[j]
    call=Forward(data,j,np.eye(d)[:,pi])
    ref=Oracle(data,d,None)
    oracle=np.array([pos.conj()@ref.inverse(call.ask(np.outer(pos,x)))
                     for x in np.eye(d)]).T
    close(oracle,call.U)
    # XOR the known image y to move the named target to zero.
    p=oracle[np.arange(d)^y]
    steps=int(sqrt(d))
    def run(U):
        # Initial test of input zero receives a nonzero answer here.
        close(U[0,0],0)
        v=np.ones(d)/sqrt(d)
        for _ in range(steps):
            marked=np.diag(v)@U.T
            one=marked[:,0]
            zero=marked.copy()
            zero[:,0]=0
            shifted=U@zero
            close(shifted,np.diag(np.diag(shifted)))
            zero=np.diag(shifted)
            # Diffuse on |-> and retain the unnormalized zero outcome.
            diff=zero-one
            new=2*diff.mean()-diff
            v=(zero+one+new)/2
        return call.final(v),norm(v)
    good=run(p)
    # With a random phase table the recurrence no longer applies.
    bad=run(p*np.exp(2j*pi*rng.random(d)))
    assert good[0]>.4
    print("given image",side,d,"calls",2*steps+1,
          "verified and not aborted",np.round(good,7),"tagged",np.round(bad,7))


def preimage(d=4,depth=2):
    """The accepting input is pi^-1(0). It is NOT independent of pi.
    Check every occupied coefficient at every possible restricted table.
    """
    rng=np.random.default_rng(684)
    gates=[unit(rng,4*d) for _ in range(depth+1)]
    known={}
    masses=[]
    for pi in permutations(range(d)):
        j=pi.index(0)
        U=np.eye(d)[:,pi]
        history=[]
        for t in range(depth+1):
            state=paths(d,t,j,U,gates[:t+1])
            safe=0.
            spend=0.
            for c,v in state.items():
                if c[j]:
                    continue
                key=(t,c,tuple(pi[i] for i,x in enumerate(c) if x))
                close(known.setdefault(key,v),v)
                safe+=norm(v)
                if t<depth:
                    spend+=norm(v.reshape(2,2,d)[1,:,j])
                else:
                    spend+=norm(v.reshape(-1,d)[:,j])
            if history:
                close(safe,history[-1][0]-history[-1][1])
            history.append((safe,spend))
        win=sum(norm(v.reshape(-1,d)[:,j]) for v in state.values())
        assert win <= 1-safe+spend+TOL
        masses.append(history+[(1-win,0)])
    avg=np.mean(masses,axis=0)
    for t in range(depth+1):
        safe,spend=avg[t]
        assert spend*(d-t)<=safe+TOL
        assert avg[t+1,0]>=safe-spend-TOL
    assert 1-avg[-1,0]<=(depth+1)/d+TOL
    print("known image epochs",depth,len(known),np.round(avg,6).tolist(),
          "success",1-avg[-1,0])


if __name__=="__main__":
    for side in [0,1]:
        actual(side)
        for size in [8,16,64]:
            relabel_control(side,size)
    readout()
    preimage()
    preimage(depth=3)
    completions()
    orbit()
