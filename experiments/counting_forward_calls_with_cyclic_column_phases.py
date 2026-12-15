"""Locate the supplied image through a monomial forward oracle.

The code tabulates columns for exact simulation. One linear application
in the algorithm is one physical call, independent of the dimension.
"""
from collections import Counter, defaultdict
from itertools import permutations, product
from math import sqrt

import numpy as np

from training_without_inverting_a_mixer_that_relabels_its_work import (
    File, Forward, close, norm, unit
)


def transfer(d,b):
    u = sqrt(b/d)
    return (1-1/d)**(b/2)*np.array([[1,-u],[u,1-u*u]])


def histogram(m):
    for r in (m-1,m):
        grouped = Counter(tuple(t.count(i)%m for i in range(3))
                          for t in product(range(3),repeat=r))
        assert grouped[0,0,0]==3*int(r==m)
    # Two distinct histories, equal frequencies. Coherence matters.
    w = np.exp(2j*np.pi*np.arange(m)/m)
    z = np.array([u**m-v**m for u,v in product(w,repeat=2)])
    close(z,0)
    assert norm(np.array([1,-1]))==2
    print("first wrap",m,"words",3**m,"residue classes",len(grouped))


def signed_batch(oracle,b,m):
    """Both live input columns, all retained copies, images and markers."""
    d,j = oracle.d,oracle.mark
    eye = np.eye(d)
    data = oracle.data
    # Read the actual forward basis, keeping an untouched input copy.
    # The word factor is constant on all misses and on all hits.
    calls = []
    for e in eye:
        v = oracle.ask(oracle.lift(e))
        ok = data.verify(v).sum()
        hit = int(round(ok))
        close(ok,hit)
        img, = np.where(np.sum(abs(v)**2,axis=0)>.1)[0]
        assert hit==(img==0)
        w = v[:,img]
        pivot = int(np.flatnonzero(abs(w)>.01)[0])
        if hit:
            amp = w[data.good].item()
        else:
            amp = w[pivot]/abs(w[pivot])
        close(abs(amp),1.)
        calls.append((img,amp,w/amp))
    for i,(img,amp,u) in enumerate(calls):
        if img:
            close(u,calls[(j+1)%d][2])
    # Keep (input copy, output label). The common miss word is factored out.
    residual = {(i,img):amp/sqrt(d-1)
                for i,(img,amp,_) in enumerate(calls) if img}
    close(sum(abs(x)**2 for x in residual.values()),1)
    final = defaultdict(lambda:np.zeros((2,2),complex))
    collided = np.zeros(2)
    input_rows = []
    refill = [(k,v*sqrt(1-1/d)) for k,v in residual.items()]
    for tup in product(range(d),repeat=b):
        # Inputs: blank, and the true marked address. Insert Π|j> in
        # each possible position for the second, without marking it.
        row = np.array([d**(-b/2),sum(float(i==j)-1/d for i in tup)*
                        d**(-(b-1)/2)/sqrt(b)])
        input_rows.append(row)
        hits = [k for k,i in enumerate(tup) if calls[i][0]==0]
        if len(hits)>1:
            collided += row**2
            continue
        amp = np.prod([calls[i][1] for i in tup])
        if not hits:
            key = tuple((i,calls[i][0]) for i in tup)
            final[key][0] += amp*row
            continue
        a, = hits
        marked = tup[a]
        assert marked==j
        # Recopy the selected address each time. The m-1 extra hits all
        # have known image and known verified word. Reset by known gates.
        for _ in range(m-1):
            val = oracle.ask(oracle.lift(eye[marked]))
            close(val[~data.good],0)
            close(val[:,1:],0)
            amp *= val[data.good,0].item()
        # Move the other registers to the front, project the saved hit
        # position onto uniform, then fill the last position on a miss.
        key = tuple((i,calls[i][0]) for k,i in enumerate(tup) if k!=a)
        for record,val in refill:
            final[key+(record,)][1] += (amp*val/sqrt(b))*row
    pre = np.array(input_rows)
    close(pre.T@pre,np.diag([1,1-1/d]))
    a = transfer(d,b)
    close(len(final),(d-1)**b)
    gram = np.zeros((2,2),complex)
    for key,v in final.items():
        close(v,a*np.prod([residual[k] for k in key]))
        gram += v.conj().T@v
    close(gram,a.T@a)
    fill_failed = a[1]**2/(d-1)
    close(np.diag(gram)+collided+fill_failed,[1,1-1/d])
    # Trial using actual measured work. Do not normalize its weight.
    for t in (1,2,5):
        x,y = np.linalg.matrix_power(a,t)[:,0]
        close(oracle.final(y*eye[j]),y*y)
        assert x*x+y*y<=1+1.e-10
    close(oracle.final(eye[j]),1)   # explicit equality gate
    return int(collided[0]>0)


def physical():
    rng = np.random.default_rng(1740)
    tests = wraps = 0
    for side in (0,1):
        f = File(1,side)
        for d,b,m in ((2,1,1),(4,1,2),(4,2,2),(4,2,3),(4,3,3),
                      (8,4,5),(16,2,7)):
            z = np.exp(2j*np.pi*rng.integers(m,size=d)/m)
            for j in range(d):
                out = rng.permutation(d)
                k = int(np.flatnonzero(out==0)[0])
                out[j],out[k] = out[k],out[j]
                assert out[j]==0
                oracle = Forward(f,j,np.eye(d)[:,out]*z)
                wraps += signed_batch(oracle,b,m)
                tests += 1
    print("signed columns",tests,"including multi-hit",wraps)



def swap_outputs(row,a):
    return tuple(0 if y==a else a if y==0 else y for y in row)


def overlap(d,m,Q):
    """Permutation, residue, control and address. The controlled oracle
    is equivalent to the whole mixer by a known correction at image zero.
    Compare to direct phase-table enumeration before and after each slot.
    """
    rng = np.random.default_rng(1+d*m+Q)
    ro = list(permutations(range(d)))
    ids = {v:i for i,v in enumerate(ro)}
    n = len(ro)
    marks = [v.index(0) for v in ro]
    res = np.array(list(product(range(m),repeat=d)))
    h = len(res)
    roots = np.exp((2j*np.pi/m)*res)
    walsh = np.exp((2j*np.pi/m)*(res@res.T))
    z = [res[:,i]==0 for i in range(d)]
    nxt = [((res-np.eye(d,dtype=int)[i])%m) @
           (m**np.arange(d-1,-1,-1)) for i in range(d)]
    # Conditional on one center the swaps are independent, including
    # the identity. Their marks are therefore independently uniform.
    branches = [[ids[swap_outputs(u,a)] for a in range(d)] for u in ro]
    pairs = [(i,j,a,b,row.index(0)) for row,S in zip(ro,branches)
             for a,i in enumerate(S) for b,j in enumerate(S)]
    assert all(Counter(marks[i] for i in S)==Counter(range(d)) for S in branches)
    def o(a,b):
        return (a.conjugate()*b).real.sum()
    def apply(v,g):
        return (v.reshape(-1,2*d)@g.T).reshape(v.shape)
    def deficit(v):
        a = np.array([v[i]*z[j][:,None,None] for i,j in enumerate(marks)])
        return 1-sum(norm(a[S].mean(axis=0)) for S in branches)/n
    v = np.zeros((n,h,2,d),complex)
    v[:,0,0,0] = 1
    actual = np.repeat(v[:,:1],h,axis=1)
    cost = D = M = 0.
    for t in range(1,Q+1):
        g = unit(rng,2*d)
        v = apply(v,g)
        actual = apply(actual,g)
        before = deficit(v)
        out = v.copy()
        ext = actual.copy()
        leave = hit = 0.
        for i,perm in enumerate(ro):
            j = marks[i]
            for x,y in enumerate(perm):
                out[i,:,1,y] = v[i,nxt[x],1,x]
                ext[i,:,1,y] = roots[:,x]*actual[i,:,1,x]
            leave += norm(v[i,z[j],1,j])/n
            hit += norm(v[i,:,1,j])/n
            close(walsh@out[i].reshape(h,-1),ext[i].reshape(h,-1))
        after = deficit(out)
        D = max(D,before,after)
        M += leave
        cost += hit
        old = new = home = others = 0.
        for i,k,a,b,c in pairs:
            j,u = marks[i],marks[k]
            both = z[j]&z[u]
            for x in {j,u,c}:
                old += o(v[i,both,1,x],v[k,both,1,x])
            for y in {0,a,b}:
                term = o(out[i,both,1,y],out[k,both,1,y])
                new += term
                if y==0:
                    home += term
                else:
                    others += term
        scale = len(pairs)
        close(after,before+(old-new)/scale)
        arrived = np.array([out[i,:,1,0]*z[j] for i,j in enumerate(marks)])
        close(home/scale,sum(norm(arrived[S].mean(axis=0)) for S in branches)/n)
        assert others/scale >= -2/d-1.e-10
        assert old/scale <= 2*sqrt(leave/d)+1/d+1.e-10
        assert hit<=2/d+8*D+1.e-10
        if m>=2:
            assert M <= D*(1+t/(m-1))+1.e-10
            potential = sum(np.dot((-res[:,j])%m,(abs(out[i])**2).sum(axis=(1,2)))
                            for i,j in enumerate(marks))/n
            close(potential,m*M-cost)
        assert D <= 2*sqrt(M*t/d) + 3*t/d + 1.e-10
        assert D <= (20+32*t/m)*t/d + 1.e-10
        v,actual = out,ext
    g = unit(rng,2*d)
    v = apply(v,g)
    success = sum(norm(v[i,:,:,j]) for i,j in enumerate(marks))/n
    assert success<=2/d+8*D+1.e-10
    print("controlled",d,m,Q,len(pairs)*Q,"pair slots",round(M,6),
          round(D,6),round(success,6))


def adverse():
    # Three antisymmetric blocks, four queries apiece. The very last
    # slot has fully wrapped phases. Its zero-image amplitude can
    # have negative inner product between adjacent permutations.
    d,m = 4,3
    w = np.exp(2j*np.pi*np.arange(d)/m)
    def value(row):
        return np.linalg.det(np.eye(d)[:,row]*w)**m/sqrt(d)
    for rho in permutations(range(d)):
        signed = np.array([value(swap_outputs(rho,a)) for a in range(d)])
        close(signed[0].conj()*signed[1:],-1/d)
        close(abs(signed.mean())**2,(1-2/d)**2/d)
    print("single swap",-1/d,"centered pair",(1-2/d)**2/d)


def schedules():
    counts = 0
    for i in range(1,29):
        d = 1<<i
        for m in sorted({1,2,3,7,17,1<<(i//2),max(1,d//3),d,d+1}):
            b = 1<<(m.bit_length()-1)
            u = sqrt(b/d)
            for Q in sorted({0,1,2*m-1,2*m,3*m,d-1,
                             *[int(x*sqrt(m*d)) for x in (.03,.5,2,7)]}):
                result = min(1,(Q+1)/d)
                if Q<m:
                    assert result==min(1,(Q+1)/d)
                elif u<=1/16:
                    t = int(min(Q//(2*m),1/(16*u)))
                    assert t*(m+b)<=Q
                    x,y = np.linalg.matrix_power(transfer(d,b),t)[:,0]
                    assert x>=1-2*t*u-1.e-9 and y>=t*u/2-1.e-9
                    result = max(result,y*y)
                assert result>=min(1,(Q+1+Q*Q/m)/d)/8192
                counts += 1
    print("schedules",counts)
    for m in (2,3,5,17,64):
        d=16384
        t=int(sqrt(d/m))
        x,y=np.linalg.matrix_power(transfer(d,m),t)[:,0]
        print("exact batch size",m,t,"rounds",2*m*t,"slots",
              round(y*y,8),"success",round(1-x*x-y*y,8),"discarded")


if __name__=="__main__":
    physical()
    for m in (2,3,5):
        histogram(m)
    adverse()
    for d in (3,4):
        for m in (1,2,3,5):
            overlap(d,m,2*m+1)
    schedules()
