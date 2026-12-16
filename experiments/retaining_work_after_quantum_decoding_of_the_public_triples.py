"""The old label, both sides of the decoder, and the actual offset.

Use all conjugate branches. Check reversible implementations that have
identical prepared decoders and disagree after subtracting their labels.
"""
from collections import Counter
from itertools import product
from math import sqrt
from random import Random

import numpy as np

from charging_free_extensions_to_orient_public_signed_clauses import rank
from testing_both_extensions_of_the_same_path_to_a_public_offset import Case, close, walsh


def valid(x,r):
    return all(x >> (2*i)&3 for i in range(r))


def dist(x,y,r):
    return sum(bool((x^y)>>(2*i)&3) for i in range(r))


def unitary(n,rng):
    return np.linalg.qr(rng.normal(size=(n,n))+1j*rng.normal(size=(n,n)))[0]


def random_decoder(c,r,D,seed):
    # Order of input registers: (prefix, work, suffix). Work starts at zero.
    rng = np.random.default_rng(seed)
    A,B,Q = 4**r,4**(c.k-r),c.Q
    W = len(c.good)
    nr = 2*A//D
    U = unitary(2*A,rng).reshape(nr,D,A,2)
    L = np.kron(U.reshape(2*A,2*A),np.eye(B))
    P = np.empty_like(L)
    for i in range(nr):
        cut = slice(i*D*B,(i+1)*D*B)
        P[cut] = unitary(D*B,rng) @ L[cut]
    f = rng.integers(0,Q,size=2*A*B)
    inp = [(x%A)*2*B+x//A for x in c.good]
    out = np.array([i//(2*B)+A*(i%B) for i in range(2*A*B)])
    work = np.arange(2*A*B)//B%2
    WQ = c.H
    chars = WQ*sqrt(Q)
    H = c.h[c.good]
    before = P[:,inp] @ chars[H]/sqrt(W)
    code = np.mean([np.sum(abs(before[f==s,s])**2) for s in range(Q)])
    mu = W/Q
    injective = len(set(c.h[:A])) == A
    if injective:
        assert code <= sqrt(mu*D*(7/9)**r)+1e-10
    # Physical XOR into the old label. Count every final work outcome.
    phase_in = before[:,:,None]*WQ
    reversed_input = phase_in[np.arange(len(P))[:,None],f[:,None]^np.arange(Q)]
    ret = np.einsum('ij,jkl->ikl',P.conj().T,reversed_input,optimize=True)
    close(np.sum(abs(ret)**2,axis=(0,1)),1)
    actual = np.einsum('ij,kjl->kil',WQ,ret,optimize=True)
    # Independent formula in the conjugate label basis.
    V = np.array([P.conj().T @ (chars[h,f,None]*P[:,inp]) for h in range(Q)])
    predicted = np.zeros_like(actual)
    for j,z in enumerate(H):
        predicted[:,np.arange(Q),np.arange(Q)^z] += V[:,:,j].T/sqrt(W)
    close(actual,predicted)
    # Keep or delete individual input columns at the first record.
    legal = [i for i in range(A) if valid(i,r)]
    u = (abs(U[:,:,:,0])**2).sum(axis=1)[:,legal]
    w = u.sum(axis=1)
    posterior = u/w[:,None]
    dmat = np.array([[dist(x,y,r) for y in legal] for x in legal])
    L0,tau = 0,1/len(legal)
    tiny = posterior @ (dmat<=L0) < tau
    assert tiny.any() and not tiny.all()
    sm = posterior*tiny
    ov = sm @ np.array([[float(valid(x^d,r)) for d in range(A)] for x in legal])
    close(ov@ov.T, len(legal)*sm@((2/3)**dmat)@sm.T)
    sel = tiny[:,[legal.index(i%A) for i in c.good]].repeat(D*B,axis=0)
    Vl = np.array([P.conj().T @ (chars[h,f,None]*P[:,inp]*sel) for h in range(Q)])
    rows = []
    for R in [1,2]:
        mark = c.hit[out,:] & (work[:,None]<R)
        hit = np.array([mark[:,H^h] for h in range(Q)])
        p = np.sum(abs(actual)**2*mark[:,None,:])/Q
        J,Jl,Jh = [np.sum(abs(x)**2*hit)/(W*Q) for x in (V,Vl,V-Vl)]
        assert p*p <= (c.occ@c.occ/W)*J+1e-12
        assert sqrt(J)<=sqrt(Jl)+sqrt(Jh)+1e-12
        if injective:
            assert J <= sqrt(D*R*mu*(7/9)**r)+1e-12
            assert Jl <= sqrt(D*mu*(tau+(2/3)**(L0+1)))+1e-12
            assert Jh <= sqrt(R*D*mu/(len(legal)*tau))+1e-12
        rows.append([p,J,Jl,Jh])
    return code,np.array(rows),injective


def full_center(c,store):
    # A single prefix trit. Scratch: record, previous suffix, h.
    assert c.k == 2
    A,B = 4,4
    R = 4 if store else 1
    Q = c.Q
    def label(x):
        return x if store else 0
    def center(r):
        return r if store else 1
    def solution(z):
        vals = np.flatnonzero(c.hit[:,z])
        return vals[0] if len(vals) else 0
    W = len(c.good)
    F = walsh(A)
    # b, x, r, y, old y, g, old label s. The initial decoder
    # creates uniform g in both versions. P is identity at g=0.
    init = np.zeros((Q,A,R,B,B,Q,Q))
    for j in c.good:
        x,y = j%A,j//A
        init[:,:,label(x),y,0,:,:] += np.einsum(
            't,g,bs->btgs',F[:,x],c.H[:,0],c.H*c.H[c.h[j]]*sqrt(Q/W))
    close(np.sum(init**2,axis=(1,2,3,4,5,6)),1)
    assert not np.any(init[:,:,:,:,1:])
    # Exactly the same amplitudes and uniform guesses for either undoing.
    mid = init[:,:,:,:,0,:,:].copy()
    for g in range(Q):
        mid[:,:,:,:,g,:] = mid[:,:,:,:,g,np.arange(Q)^g]
    mid = np.einsum('ij,brtyjs->brtyis',c.H,mid,optimize=True)
    comp = []
    for lookup in (False,True):
        # Undo the prediction register after the old-label XOR.
        after = np.zeros_like(init)
        for r,y,g in product(range(R),range(B),range(Q)):
            if not lookup or g == 0:
                after[:,:,r,y,0,g,:] = mid[:,:,r,y,g,:]
                continue
            z = solution(g^c.h[center(r)+A*y])
            d = z%A ^ center(r)
            # Store y, compute z_B and kick back the prefix change d.
            # The map is on the occupied blank suffix work sector.
            after[:,:,r,z//A,y,g,:] = mid[:,:,r,y,g,:]*F[None,:,d,None]*sqrt(A)
        end = np.einsum('ij,bjrkwgs->birkwgs',F,after,optimize=True)
        for x in range(A):
            end[:,x] = end[:,x,np.arange(R)^label(x)]
        close(np.sum(end**2,axis=(1,2,3,4,5,6)),1)
        observed = np.sum(end**2,axis=(4,5,6))
        pred = np.zeros_like(observed)
        for b,j in product(range(Q),c.good):
            x,y = j%A,j//A
            g = b^c.h[j]
            if lookup and g:
                z = solution(g^c.h[center(label(x))+A*y])
                change = z%A ^ center(label(x))
                x2,y2,rec = x^change,z//A,label(x)^label(x^change)
            else:
                x2,y2,rec = x,y,0
            pred[b,x2,rec,y2] += 1/W
        close(pred,observed)
        hit = c.hit.T.reshape(Q,B,A).transpose(0,2,1)
        per = np.sum(observed*hit[:,:,None,:],axis=(1,3))
        if not lookup:
            close(per.sum()/Q,1/Q)
        elif store:
            close(per.sum(axis=1),c.occ>0)
        comp.append([per.sum()/Q,per[:,0].sum()/Q])
    return np.array(comp)


def hamming():
    # Two independent checks over F3, with exactly one column on each line.
    checks = [(1,0),(0,1),(1,1),(1,2)]
    def synd(x):
        digits = [(x>>(2*i)&3)-1 for i in range(4)]
        return tuple(sum(a*b for a,b in zip(digits,v,strict=True)) % 3
                     for v in zip(*checks))
    centers = [x for x in range(256) if valid(x,4) and synd(x)==(0,0)]
    assert len(centers) == 9
    cover = {}
    for x in range(256):
        if valid(x,4):
            z, = [c for c in centers if dist(c,x,4)<=1]
            cover[x] = z
    assert set(Counter(cover.values()).values()) == {9}
    print("ternary centers",centers,"cover",len(cover))
    return cover


def larger(c,cover):
    # This uses the verified permutation action after the circuit comparison above.
    # The first legal word is found by a paid exhaustive scan in the construction.
    assert c.k == 5 and c.occ.max() <= 15
    z = np.array([next((i for i in c.good if c.h[i]==b),0) for b in range(c.Q)])
    force = np.array([2.**(1-i) if i else 0 for i in c.occ])
    hit = np.zeros((c.Q,3))
    for j in c.good:
        deltas = [0,j%256^cover[j%256],j%256^85]
        for a,d in enumerate(deltas):
            y = z[np.arange(c.Q)^c.h[d]]^d
            y[c.h[j]] = j
            hit[:,a] += c.hit[y,np.arange(c.Q)]/len(c.good)
    close(hit[:,0],c.occ>0)
    return hit.T@force/force.sum(),force.sum()/c.Q


def main():
    rng = Random(216)
    marks = 0
    codes = []
    costs = []
    total = 0
    for k,m,r in [(2,3,1),(3,4,2),(3,5,2)]:
        for j in range(4):
            c = Case(k,m,100+j,j==3)
            if j==0:
                marks += c.trials(73)[1]["calls"]
            for D in [1,2]:
                code,table,good = random_decoder(c,r,D,rng.getrandbits(32))
                codes.append(code)
                costs.append(table)
                total += int(good)
            if k==2 and not j:
                for store in [False,True]:
                    print("retained dimension",4 if store else 1,
                          "all/clean at blank/lookup",full_center(c,store).round(9).tolist())
    costs = np.array(costs)
    print("physical trials",marks,"random",len(codes),"injective",total)
    print("mean code p J Jlight Jheavy",round(np.mean(codes),9),
          costs.mean(axis=0).round(9).tolist())
    print("max p-J interference",round(np.abs(costs[:,:,0]-costs[:,:,1]).max(),9))
    cover = hamming()
    for m in [8,10]:
        rates = [larger(Case(5,m,i,False),cover) for i in range(9)]
        print("width",m,"mean conditional exact/cover/single",
              np.mean([r for r,_ in rates],axis=0).round(9).tolist(),
              "mean force",round(np.mean([w for _,w in rates]),9))


if __name__ == "__main__":
    main()
