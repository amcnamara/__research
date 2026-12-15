"""Check single-clock parity and local product readout.

Use the public tick rule from the matching reduction. Construct the orbit
directly (rather than applying the successor with its relocated vertex).
Numeric Fourier calculations below use explicit finite test cases only.
"""
from itertools import product
from math import pi, sin, sqrt

import numpy as np

from succinct_reversible_orbits_in_a_fixed_matching_proof import QuantifiedClock
from reading_a_quantified_bit_from_two_permutation_questions import layout


def direct(prefix, clauses):
    # Truth table in lexical order, with adjacent entries paired from inside.
    v = [int(all(any(a[abs(b)-1] == int(b>0) for b in clause) for clause in clauses))
         for a in product(range(2), repeat=len(prefix))]
    for q in reversed(prefix):
        op = min if q == "A" else max
        v = [op(x,y) for x,y in zip(v[::2],v[1::2])]
    return v[0]


def clock(prefix, clauses, stretch=1):
    source = QuantifiedClock(prefix,clauses)
    w = 1 << source.width
    h = w*stretch
    tick = 4*h
    n = tick*w
    assert w >= 8
    order = []
    # One blank tick at the end of the native calculation. In the spaced
    # control use exactly stretch slots per operation, delaying every gate.
    gates = [source.gate(t//stretch) if t%stretch == stretch-1 else None
             for t in range(h)]
    truth = direct(prefix,clauses)
    for b in [0,1]:
        for key in range(b,w,2):
            x = key
            for t,g in enumerate(gates):
                order.append(t*w+x)
                if g is not None:
                    x = g.apply(x)
            if key < 2:
                assert x == (key ^ truth)
            for t,g in enumerate(reversed(gates),h):
                order.append(t*w+x)
                if g is not None:
                    x = g.apply(x)
            assert x==key
            order.extend(range(2*h*w+key,n,w))
    assert order.pop(0)==0
    pos = order.index(h*w)
    assert pos+1 == h+truth*n//2
    order.insert(pos+1,0)
    assert len(set(order))==n
    order = np.array(order)
    successor = np.empty(n,int)
    successor[order] = np.roll(order,-1)
    a,b = (2*h+1)*w,2*h*w+1
    if stretch == 1:
        data,i,j,width = layout(prefix,clauses)
        assert (a,b,w)==(i,j,width)
        assert np.array_equal(data,successor)
    # Measure the actual lengths on both cycles after crossing two links.
    cut = successor.copy()
    cut[a],cut[b] = cut[b],cut[a]
    def count(i):
        k,m = cut[i],1
        while k!=i:
            k,m = cut[k],m+1
        return m
    sizes = [count(i) for i in (a,b)]
    assert sorted(sizes)==[n//2-1+truth,n//2+1-truth]
    time = np.arange(n)//w
    idle = time>=2*h
    parity = np.empty(n,int)
    parity[order] = 1-2*(np.arange(n)%2)
    shape = (1-2*(time%2))*(1-2*truth*(np.arange(n)%2))
    assert abs(sum(parity[idle]*shape[idle]))==n//2
    return order,w,truth,sizes


def vectors(order,w):
    n = len(order)
    u0 = np.repeat([1.,0.],n//2)*sqrt(2/n)
    u1 = np.roll(u0,n//2)
    t = np.arange(n)
    z = u1*(1-2*((t//w)%2))
    return [u0,u1], [z,z*(1-2*(t%2))]


def check_clocks():
    seen = [0,0]
    for d in (1,2,3):
        # Matrix can be forced by either the outermost or the innermost bit.
        for prefix in map("".join,product("AE", repeat=d)):
            for clauses in ([(d,)], [(1,),(-1,)], [(1,-d),(-1,d)]):
                for stretch in (1,2):
                    order,w,q,sizes = clock(prefix,clauses,stretch)
                    u,z = vectors(order,w)
                    v = np.empty_like(order, dtype=float)
                    v[order] = (1-2*(np.arange(len(order))%2))/sqrt(len(order))
                    assert np.allclose([2*(v@x)**2 for x in z], [1-q,q])
                    seen[q]+=1
                    if not seen[q]%2 and seen[q] <= 2:
                        print("stretched",q,sizes)
    print("full clock comparisons",seen,"through",len(order))


def readings(order,w,q,step):
    n = len(order)
    h = n//2
    block, z = vectors(order,w)
    probe = z[1]
    u = sum(block)/sqrt(2)
    def columns(ket):
        # In Alice's basis and Bob's conjugate basis.
        return np.fft.fft(ket[order])/sqrt(n), np.fft.ifft(ket[order])*sqrt(n)
    # Two Schmidt flags, nonuniform probabilities. The two players' blocks
    # are different complex Hermitian reflections. Only mix nearby modes.
    probs = [.8,.2]
    gap = 2*sin(pi*step/(2*n))**2
    t = 1/(256*n*n*gap)
    blocks = []
    for k, p in enumerate(probs):
        s = (-1)**k * sqrt(t/(2*p))
        c = sqrt(1-s*s)
        R = np.eye(h,dtype=complex)
        idx = np.ix_([0,step],[0,step])
        R[idx] = [[c,-s],[s,c]]
        d = np.exp(-1j*pi*np.arange(h)/n)
        # The measured Bell pairs use the state sum |g(j),j>.
        S = d[:,None]*R*d.conj()[None,:]
        assert np.allclose(R[idx].conj().T@R[idx],np.eye(2))
        assert np.allclose(S[idx].conj().T@S[idx],np.eye(2))
        blocks.append((R,S))
    def apply(X,k):
        return np.r_[X.conj().T@k[h:], X@k[:h]]
    def trace(x0,x1,y0,y1):
        # The prior flag is kept, so each contraction uses the SAME k.
        return sum(p*np.vdot(x0,apply(R,y0))*np.vdot(x1,apply(S,y1))
                   for p,(R,S) in zip(probs,blocks))
    def cost():
        lam = np.exp(-2j*pi*np.arange(n)/n)
        full = np.zeros((n,n),complex)
        for p, (R,S) in zip(probs,blocks):
            full[h:,:h] += p*R*S
            full[:h,h:] += p*(R*S).conj().T
        assert abs(abs(full).sum()-n)<2.e-12
        beta = .5*(full.sum()-np.vdot(lam,full@lam)).real/n
        assert abs(1-beta-1/(64*n**3))<2.e-15
        assert abs(full[h,0]-1+t)<1.e-14
        return beta
    def estimate():
        v = 0.
        for x,y in product(block,repeat=2):
            for phase,sgn in ((1,1),(1j,-1)):
                for a,b in product((-1,1),repeat=2):
                    left = columns((x+phase*a*probe)/sqrt(2))[0]
                    right = columns((y+phase*b*probe)/sqrt(2))[1]
                    v += .25*sgn*a*b*trace(left,right,left,right).real
        return v
    expected = 2*trace(*columns(probe),*columns(u)).real
    actual = estimate()
    assert abs(actual-expected)<1.e-12 and abs(actual-q)<=.25
    print('mix',q,step,'loss scaled %.10f signal %.9f'%(n**3*(1-cost()), actual))


def run():
    check_clocks()
    for prefix in ('A','E'):
        order,w,q,_ = clock(prefix,[(1,)])
        for k in (1,2):
            readings(order,w,q,k)


if __name__ == "__main__":
    run()
