"""Average product responses on the moved clock using its nominal time order."""
from fractions import Fraction
from itertools import product
from math import cos, pi, sin, sqrt

import numpy as np

from succinct_reversible_orbits_in_a_fixed_matching_proof import QuantifiedClock


def clock(prefix, w):
    old = QuantifiedClock(prefix, [(1,)])
    width = 1 << old.width
    assert w >= width and not w & (w-1)
    gates = [old.gate(t) for t in range(width)]
    # The high work bits are present at all times, even on a dirty lap.
    return [None]*(w-width) + gates + gates[::-1] + [None]*(3*w-width)


def public(t, x, w):
    return 4*w*((x//2)+(x%2)*(w//2))+t


def moved(gates, w):
    n = 4*w*w
    y = np.arange(w)
    cycle = np.empty((w,4*w), dtype=int)
    for t,g in enumerate(gates):
        cycle[:,t] = t*w+y
        if g is not None:
            y = np.array([g.apply(int(x)) for x in y])
    assert np.array_equal(y,np.arange(w))
    a = np.vstack([cycle[::2],cycle[1::2]]).ravel()
    assert len(set(a))==n and a[0]==0
    mark = np.flatnonzero(a==w*w).item()
    return np.r_[a[1:mark+1],0,a[mark+1:]]


def scores(w, q, shift):
    # Small clocks retain fewer blank bits. Use every tested frequency,
    # all eight preparations, and actual local observables in Fourier order.
    n = 4*w*w
    h,k = n//2,n//512
    order = moved(clock("AE"[q],w),w)
    t,x = np.divmod(order,w)
    a = public(t,x,w)
    signs = 1-2*((t+x)%2)
    gap = sin(shift*pi/n)**2
    loss = 1/(65536*n*n)
    # Rotate disjoint pairs at spacing one or two before swapping the two spectral halves.
    # Both parties use conjugate observables, so off-pair masses are squares.
    angles = [0.,sqrt(loss*n/(2*k*gap)),1.]
    def act(f, s):
        z = np.roll(f,h)
        c = sqrt(1-s*s)
        for base, sign in ((h,1.),(0,-1.)):
            v = z[base:base+k].reshape(-1,2,shift)
            v[:] = np.array([[c,-sign*s],[sign*s,c]]) @ v
        return z
    def bias_loss(s):
        # Evaluate using the actual shift phases at the altered slots.
        cost = 0.
        for j in range(k):
            for src,dst in [(j,h),(j+h,0)]:
                for i,y in [(j,sqrt(1-s*s)),(j^shift,s)]:
                    l = dst+i
                    cost += y*y*sin(pi*(l-src-(h if src<h else -h))/n)**2
        return cost/n
    costs = [bias_loss(s) for s in angles]
    assert abs(costs[1]/loss-1)<1.e-12
    assert abs(costs[2]*n/(2*k*gap)-1)<1.e-12
    total = np.zeros(3)
    for j in range(k):
        g = np.exp((2j*pi/n)*((j*a)%n))/sqrt(n)
        z = signs*g
        f0 = np.fft.fft(g)/sqrt(n)
        f1 = np.fft.fft(z)/sqrt(n)
        # Bob's vectors in his conjugate eigenbasis use the conjugate columns.
        # His independently chosen phase is the SAME setting as Alice's.
        for m,s in enumerate(angles):
            M = np.stack([f0,f1],axis=1)
            R = M.conj().T @ np.stack([act(f0,s),act(f1,s)],axis=1)
            assert np.max(abs(R-R.conj().T))<1.e-12
            val = 0.
            for phase,l,r in product((1,1j),(-1,1),(-1,1)):
                u = np.array([1,phase*l])/sqrt(2)
                v = np.array([1,phase*r])/sqrt(2)
                val += .25*l*r*(phase**2*np.vdot(u,R@u)*np.vdot(v,R.conj()@v)).real
            assert abs(val-abs(R[1,0])**2)<1.e-12
            total[m] += val/k
    print("full band",w,q,k,shift,"perfect, boundary, erased", np.round(total,7))
    assert max(abs(total[:2]-q))<.3
    if shift==2 or q:
        assert total[2]<.15
    else:
        # An odd displacement sees the square wave on odd work names.
        assert total[2]>.3


def compressed(q):
    # The full padding rule, d=1. The rows are laps and each untouched
    # interval is counted in one batch. We keep all actual dirty work names.
    w = 1<<16
    n = 4*w*w
    h = 8
    gates = clock("AE"[q],w)
    x = np.arange(w,dtype=np.int64)
    y = x
    until = q*n//2+w
    counts = {}
    for t,len_t in [(0,1),(1,w-h-1)] + [(t,1) for t in range(w-h,w+h)] + [(w+h,3*w-h)]:
        l = public(t,x,w)
        pos = np.where(l==0,until,l-(l<=until))
        diff = pos-public(t,y,w)
        wrong = (pos-t-q*(y+1))%2
        # Coding preserves negative displacements.
        keys, mult = np.unique(2*diff+wrong,return_counts=True)
        for key, cnt in zip(keys,mult):
            key = divmod(int(key),2)
            counts[key] = counts.get(key,0)+int(cnt)*len_t
        if gates[t] is not None:
            y = np.array([gates[t].apply(int(b)) for b in y],dtype=np.int64)
    assert np.array_equal(x,y) and sum(counts.values())==n
    bad = sum(r for (d,f),r in counts.items() if abs(d)>1 or f)
    assert bad*131072 <= 9*n
    max_sq = 0.
    for j in (0,1,n//65536,1234567,n//1024,n//512-1):
        for target in (False,True):
            err = sum(r*abs(np.exp((2j*pi/n)*((j*d)%n))*(-1)**(target*f)-1)**2
                      for (d,f),r in counts.items())/n
            max_sq = max(max_sq,err)
    assert max_sq<.03**2
    print("full padding",q,n,"names,",bad,"exceptions, max sampled error %.8f"%sqrt(max_sq))


if __name__=="__main__":
    # Certificate for every frequency, using pi < 22/7.
    assert (Fraction(3,100)-Fraction(44,7*512))**2 > Fraction(4*9,131072)
    for q in (0,1):
        for w in (64,128):
            for shift in (1,2):
                scores(w,q,shift)
        compressed(q)
