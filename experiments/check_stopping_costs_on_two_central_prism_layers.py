"""Exact forward and backward transports for readers with a classical stopping record."""

from math import comb
import numpy as np


def walsh():
    g = np.ones((1,1),dtype=np.int64)
    for _ in range(4):
        g = np.block([[g,g],[g,-g]])
    assert np.array_equal(g.T@g,16*np.eye(16,dtype=np.int64))
    return g


def experiment(m,a,depth,seed):
    b = m-a
    words = np.array([x for x in range(1<<m) if x.bit_count() in (a,b)],dtype=np.int64)
    N = comb(m,a)
    assert len(words)==2*N
    x = np.where(np.array([u.bit_count()==a for u in words]))[0]
    y = np.where(np.array([u.bit_count()==b for u in words]))[0]
    y0,x0 = np.nonzero((words[x][None,:]&words[y][:,None])==words[x][None,:])
    r = comb(b,a)
    assert np.all(np.bincount(y0)==r) and np.all(np.bincount(x0)==r)
    i,j = y[y0],x[x0]
    # The unused addresses supply a phase reference. Each other address asks
    # a single bit of a partner reply on which the two layouts differ.
    signs = 1-2*((words[:,None]>>np.arange(16))&1)
    rng = np.random.default_rng(seed)
    H = walsh()
    forward = [np.ones((2*N,16),dtype=np.int64)]
    stopped = []
    # After t calls all amplitudes have denominator 4^(t+1).
    # Terminating coordinates are measured, with no subsequent interference.
    for t in range(1,depth+1):
        halt = np.ones(16,dtype=bool) if t==depth else rng.random(16)<.35
        outcome = 1-2*rng.integers(2,size=16)
        after = (forward[-1]*signs)@H
        stopped.append((halt,after*halt*outcome))
        forward.append(after*(~halt))
    assert not forward[-1].any()
    end = 16**(depth+1)
    cost = np.zeros(2*N,dtype=np.int64)
    # Backward at t has denominator 4^(2*depth+1-t). Its pairing with the
    # forward state has the fixed denominator end, including the stop flags.
    K = np.zeros_like(forward[0])
    pairwise = np.zeros(len(i),dtype=np.int64)
    for t in reversed(range(depth)):
        F = forward[t]
        alive = (F*F).sum(axis=1)*16**(depth-t)
        cost += alive
        halt,record = stopped[t]
        # Project onto the continuing subspace before restoring this frame.
        # The discarded inverse image occupies unused halt ancillas.
        pulled = (K*(~halt)+record*16**(depth-t-1))@H.T
        K = pulled*signs
        # These limits also keep the squared norms inside int64.
        assert depth<=4 and abs(K).max()<=4**9
        assert np.all((K*K).sum(axis=1)<=alive*16**(depth-t))
        term = ((signs[i]-signs[j])*(pulled[i]*F[j]+F[i]*pulled[j])).sum(axis=1)
        pairwise += term
        assert b*abs(term.sum()) <= 2*r*(b-a)*alive.sum()
    mean_sign = (K*forward[0]).sum(axis=1)
    assert abs(mean_sign).max()<=end
    assert np.array_equal(pairwise,mean_sign[i]-mean_sign[j])
    delta = abs(mean_sign[y].sum()-mean_sign[x].sum())
    assert b*delta <= 2*(b-a)*cost.sum()
    return len(i),int(delta>0),int(cost.max()!=cost.min())


if __name__=="__main__":
    runs = [experiment(m,a,d,k) for m in range(4,11,2) for a in range(1,m//2)
            for d in (2,3,4) for k in range(12)]
    totals = tuple(map(sum,zip(*runs)))
    assert all(totals)
    print("stopping tests, pairs, distinct biases, distinct costs",len(runs),totals)
