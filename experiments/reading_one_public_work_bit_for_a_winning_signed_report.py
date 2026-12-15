"""Choose one work bit separately from writing a circuit that prepares it."""
from fractions import Fraction as F
from math import sqrt

import numpy as np

from counting_early_verifier_queries_for_a_single_report_phase import (
    H, File, Oracle, close
)


def public_circuit(rows):
    """Uniform random input, reversible test into a clean low output bit."""
    n = len(rows)
    w = np.ones((1,1))
    while len(w)<n:
        w = np.kron(w,H)
    assert len(w)==n
    i = np.arange(2*n)
    return np.kron(w,np.eye(2))[i ^ np.array(rows,dtype=int)[i>>1]]


def count_rows(m,a,mode):
    n = 1<<m
    assert m>=1 and 0<=a<=n
    third = n-1 if mode=="PP" else n
    fourth = 0 if mode=="PP" else n-1
    counts = (a,a,third,fourth)
    rows = tuple(i<k for k in counts for i in range(n))
    winner = (a>n//2 if mode=="PP" else a>0)
    assert sum(rows) != 2*n and (sum(rows)>2*n)==winner
    return rows


def check(c,rng,expected=None):
    """C, fresh copy wire, public control on all-zero work, then every clause."""
    d = len(c)*2
    perm = np.arange(d)
    perm = perm ^ ((perm>>1)&1)
    u = np.kron(c,np.eye(2))
    # Control copy from low circuit bit to a new even/odd sector.
    s = u.conj().T @ u[perm]
    xi = s[:,0]
    p = np.vdot(c[1::2,0],c[1::2,0]).real
    if expected is not None:
        close(p,float(expected))
    close(s,s.conj().T)
    close(s@xi,np.eye(d)[0])
    zero = np.eye(d)[:2]
    plus = zero.sum(axis=0)/sqrt(2)
    held = np.arange(d)&1
    norms = []
    for side in (0,1):
        f = File(1,side)
        assert len(f.rows)==8 and f.words[f.good].tolist()==[side]
        base = Oracle(f,d,0)
        phase = f.target/4
        pin = f.good & ((f.words&1)!=side)
        def verified(work,ph=phase,back=False):
            # Row array for word amplitudes, final dimension is work.
            state = base.forward(np.outer(ph,s@work))
            close(abs(state[pin]).sum(),0.)
            if back:
                ret = base.inverse(state*f.good[:,None])@s.conj()
                close(ret,np.vdot(xi,work)*np.outer(phase,xi))
            return f.verify(state).sum()
        close(verified(xi),1.)
        close(verified(plus,back=True),.5)
        # Arbitrary phase function of the individual ordered failures.
        key = [tuple(all((int(w)>>(abs(lit)-1))&1==int(lit<0)
                         for lit in row) for row in f.rows) for w in f.words]
        table = {k:np.exp(1j*rng.uniform(-3,3)) for k in sorted(set(key))}
        bad = np.array([table[k] for k in key])/4
        for b,x in enumerate((1-p,p)):
            keep = held==b
            close(xi[b],x)
            close(verified(zero[b]),x*x)
            close(verified(zero[b],bad),x*x*abs(np.vdot(phase,bad))**2)
            proj = xi*keep
            close(np.vdot(proj,proj),x)
            if x>1e-12:
                close(verified(proj/sqrt(x)),x)
            # Hoyer's Q with both phases i, omitting an overall minus.
            seeded = s@(np.where(keep,1j,1)*xi)
            seeded[0] *= 1j
            trial = s@seeded
            failure = np.vdot(trial[~keep],trial[~keep]).real
            close(failure,(1-x)*(1-2*x)**2)
            close(trial[~keep],1j*(1-2*x)*xi[~keep])
            raw = verified(keep*trial)
            close(raw,x*(1-failure))
            fallback = raw + failure*verified(zero[b])
            close(fallback,x-x*(1-x)**2*(1-2*x)**2)
            if x>=.5-1e-12:
                assert raw>=.5-1e-10
            norms.append((x*x,x,raw,fallback))
    close(np.array(norms[:2]),np.array(norms[2:]))
    return np.array(norms[:2])


def main():
    rng = np.random.default_rng(1724)
    for p in [0,.1,.5,.9,1]:
        t = np.array([[sqrt(1-p),-sqrt(p)],[sqrt(p),sqrt(1-p)]])
        print("rotation",p,check(t,rng,p).round(7).tolist())
    count = 0
    for m in (1,2,3):
        for a in range(1+(1<<m)):
            for mode in ("SAT","PP"):
                rows = count_rows(m,a,mode)
                p = F(sum(rows),len(rows))
                table = check(public_circuit(rows),rng,p)
                for j,threshold in enumerate((.25,.5,.5,.5)):
                    assert np.flatnonzero(table[:,j]>=threshold).tolist()==[int(p>F(1,2))]
                count += 1
    for k in (2,4,8,16):
        for _ in range(3):
            w = rng.normal(size=(k,k))+1j*rng.normal(size=(k,k))
            q,_ = np.linalg.qr(w)
            check(q,rng)
    print("reversible",count,"dense complex",12,"signed originals",2*(count+17))
    for m in (4,10,65,256,2048):
        den = 4<<m
        for delta in (-1,1):
            x = F(den//2+delta,den)
            raw = x*(1-(1-x)*(1-2*x)**2)
            assert (raw>F(1,2))==(x*x>F(1,4))==(delta>0)
            assert (1-x)**2-x*x == F(-2*delta,den)
    print("exact adjacent counts through 2048 random bits")


if __name__ == "__main__":
    main()
