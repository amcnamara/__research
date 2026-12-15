"""Forward-only search when the outgoing permutation has no image hint.

Basis columns are simulated explicitly for the small cases. A multiplication
by that matrix is one forward call. No inverse circuit is available.
"""
from collections import defaultdict
from itertools import permutations, product
from math import asin, ceil, cos, pi, sin, sqrt

import numpy as np

from training_without_inverting_a_mixer_that_relabels_its_work import (
    File, Forward, Oracle, close, seed, norm
)


def columns(o):
    """Check and strip the word of every forward query on a fixed eigenstate."""
    f = o.data
    neg = seed(f.k)
    pos = neg.reshape(-1,2,4)[:,::-1,:].copy().flatten()
    expected = Oracle(f,1,None).forward(pos[:,None]).ravel()
    close(Oracle(f,1,0).forward(pos[:,None]).ravel(),expected)
    plain, flags, images = [], [], []
    uniform = o.lift(np.eye(o.d)[0])[:,0]
    miss = Oracle(f,1,None).forward(uniform[:,None]).ravel()
    for label in np.eye(o.d):
        out = o.ask(np.outer(pos,label))
        col = expected.conj()@out
        close(out,np.outer(expected,col))
        plain.append(col)
        trial = o.ask(o.lift(label))
        hit = f.verify(trial).sum()
        flags.append(int(round(hit)))
        close(hit,flags[-1])
        want = f.good.astype(complex) if flags[-1] else miss
        close(trial,np.outer(want,col))
        images.append(want.conj()@trial)
    return np.array(plain).T,flags,images


def orders(o):
    """The two slot orders interfere after coherently moving the hit."""
    d = o.d
    fixed = o.ask(o.lift(np.full(d,1/sqrt(d))))
    ok = o.data.good
    hit,miss = fixed[ok].ravel(),fixed[~ok]
    ab = np.kron(hit,miss)
    ba = np.kron(miss,hit)
    close(np.vdot(ab,ba),0.)
    sorted_ba = ba.reshape(len(miss),d,d).transpose(0,2,1).reshape(ab.shape)
    close(ab,sorted_ba)
    close(norm((ab+sorted_ba)/sqrt(2)),2*(d-1)/d**2)
    # The unadvised image cannot just be reset to label zero.
    return norm(hit[:1])


def stop(d):
    # The sign can equally be computed by an integer recurrence.
    theta = asin(1/sqrt(d))
    t = ceil(pi/(2*theta)-1.e-10)
    assert cos(t*theta)<=1.e-10 and cos((t-1)*theta)>0
    return t


def erasure(P,label,image):
    """Physical contractions given only a saved hit address and its image."""
    d = len(P)
    h = np.full(d,1/sqrt(d))
    x,v = 0j,image.copy()
    theta = asin(h[0])
    t = stop(d)
    a,b = 0,1
    total_fail = 0.
    for i in range(t):
        # First branch is blank, second holds an arbitrary address.
        # In the blank branch prepare |z,z> uniformly, discarding z=label.
        temp = np.diag(x*h)
        total_fail += abs(x*h[label])**2
        temp[label,label] = 0
        # First controlled call, on the first register in that branch.
        joint = P@temp
        close(joint[:,label],0.)
        # Other branch puts label in the second register. The known
        # equality to label now erases the branch flag reversibly.
        joint[:,label] += v
        # Second forward call, on the second register. Reject unequal
        # outputs (off diagonal). Retain one copy of their common label.
        joint = (P@joint.T).T
        keep = np.diag(joint)
        total_fail += norm(joint)-norm(keep)
        x = h@keep
        v = keep-x*h
        close(abs(x)**2+norm(v)+total_fail,1.)
        # Independent exact stop sign for the ideal basis image input.
        a,b = (d-1)*a+b,(d-1)*(b-a)
        assert (b<=0)==(i+1==t)
        close(x,(a/d**(i+1))*sqrt(d))
        close(np.vdot(image,v),b/d**(i+1))
        close(x,cos(theta)**i*sin((i+1)*theta))
    close(abs(x)**2+total_fail+norm(v),1.)
    assert x.real>=1-2/sqrt(d)
    return x


def matrix(d,b,a):
    u = sqrt(b/d)
    return (1-1/d)**(b/2)*np.array([[1,-u],[a*u,a*(1-u*u)]])


def batch(o,b):
    d = o.d
    P,flags,images = columns(o)
    # A unique hit is guaranteed to have its own address retained in
    # the coherent computation. Only that slot supplies this parameter.
    label, = np.flatnonzero(flags)
    a = erasure(P,label,images[label])
    out = [(i,int(np.argmax(abs(images[i])))) for i in range(d)]
    for i,pair in enumerate(out):
        close(images[i],np.eye(d)[pair[1]])
    # Compute the two exact live columns on all histories.
    residual = defaultdict(lambda:np.zeros((2,2),complex))
    multi = np.zeros(2)
    for word in product(range(d),repeat=b):
        row = np.array([d**(-b/2),sum(int(i==label)-1/d for i in word)*
                        d**(-(b-1)/2)/sqrt(b)])
        hits = [k for k,i in enumerate(word) if flags[i]]
        records = tuple(out[i] for i in word)
        if not hits:
            residual[records][0] += row
        elif len(hits)>1:
            multi += row**2
        else:
            k, = hits
            tail = records[:k]+records[k+1:]
            # Erase the position by its uniform overlap. Apply the
            # already checked eraser, then the fresh miss-only query.
            for j,pair in enumerate(out):
                if not flags[j]:
                    residual[tail+(pair,)][1] += row*a/sqrt(b*d)
    want = matrix(d,b,a)
    close(len(residual),(d-1)**b)
    for block in residual.values():
        close(block,want*(d-1)**(-b/2))
    # Explicit total probability of projection, multi-hit, eraser,
    # refill and all surviving branches from the two input columns.
    reached = abs(matrix(d,b,1)[1])**2*d/(d-1)
    erased_bad = reached*(1-abs(a)**2)
    refill_bad = reached*abs(a)**2/d
    proj_bad = np.array([0,1/d])
    close(proj_bad+multi+erased_bad+refill_bad+
          np.sum(abs(want)**2,axis=0),np.ones(2))
    close(o.final(np.eye(d)[o.mark]),1.)  # public equality gate
    for rounds in (1,2,5):
        x,y = np.linalg.matrix_power(want,rounds)[:,0]
        close(o.final(y*np.eye(d)[label]),abs(y)**2)
        assert abs(x)**2+abs(y)**2<=1+1.e-10
    return a.real


def signed():
    total = 0
    rng = np.random.default_rng(1744)
    for side in (0,1):
        for d,b in ((4,2),(8,2),(16,3),(64,2)):
            f=File(1,side)
            instances = (product(permutations(range(d)),range(d)) if d==4 else
                         [(rng.permutation(d),int(rng.integers(d))) for _ in range(4)])
            amplitudes,zeros = [],[]
            for perm,j in instances:
                o = Forward(f,j,np.eye(d)[:,perm])
                zeros.append(orders(o))
                amplitudes.append(batch(o,b))
                total += 1
            close(min(amplitudes),max(amplitudes))
            if d==4:
                close(np.mean(zeros),1/d**2)
            print("sign",side,"d,b",d,b,"erase",round(amplitudes[0],9),
                  "tested",len(zeros))
    print("signed trials",total)



def schedules():
    for exponent in range(4,45):
        d = 1<<exponent
        b = 1<<(exponent//2)
        u = sqrt(b/d)
        t = stop(d)
        theta = asin(1/sqrt(d))
        a = (1-1/d)**((t-1)/2)*sin(t*theta)
        cap = b+2*t+1
        assert a>=1-4*u*u-1.e-9
        for h in (1/16,1):
            rounds = int(h/u)
            cost = rounds*cap
            x,y = np.linalg.matrix_power(matrix(d,b,a),rounds)[:,0]
            if h==1/16:
                assert x>=1-2*rounds*u-1.e-7
                assert y>=rounds*u/2-1.e-7
                if u<=1/32:
                    assert y*y>=1/4096-1.e-9
            elif exponent%8==0:
                print("bits",exponent,"b,t,rounds",b,t,rounds,
                      "calls",cost,"discarded",round(1-x*x-y*y,8),
                      "success",round(y*y,8),"shifted",round(min(1,(cost+1)/d),8))
        # Repeated fresh attempts without erasure.
        naive = 1-(1-1/d)**cost
        if exponent>=24:
            assert y*y>naive
    print("schedules",2*(45-4))


if __name__=="__main__":
    signed()
    schedules()
