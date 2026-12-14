"""Measure the unnormalized final word mass under a fixed random-site walk."""
from fractions import Fraction as F
from itertools import product
from math import comb
from collections import Counter
import numpy as np

from writing_a_public_sat_word_after_a_local_walk_rejection import (
    COLD, HOT, printed, stop_table
)


def sectors(decorated):
    job = printed(decorated)
    cells = stop_table(*job)
    answer = Counter()
    for (a,b,loss),n in cells.items():
        if 32*loss < 3*2040:
            answer[2*a+b] += n
    print('passing counts per 2^59 sites',[answer[j] for j in range(4)])
    pay = np.array([float(F(answer[j],2**59)) for j in range(4)])
    print('fractions',pay)
    assert [answer[j] for j in range(4)] == [272774187555981108]*2+[272774187555889926]*2
    return pay


def kernels(damage):
    # Syndrome increment 3 has 59 copies, 2 has one, 1 has one.
    e = np.array([damage,damage+1,63-damage,64-damage])
    mu = float(HOT)**e
    cold = float(COLD)**e
    P = np.zeros((4,4))
    for i in range(4):
        for delta,copies in ((1,1),(2,1),(3,59)):
            j = i^delta
            P[i,j] = copies*cold[j]/(2*61*(cold[j]+cold[i]))
        P[i,i] = 1-P[i].sum()
    return mu/mu.sum(),P


def arcs(P,initial,signs,ts):
    D = np.sqrt(P*P.T)*signs
    a,b = initial.copy(),np.zeros_like(initial)
    for t in range(1,max(ts)+1):
        a,b = -b,a+2*D@b
        if t not in ts:
            continue
        for sense in (-1,1):
            # Exact word totals with work retained.
            x,y = .5*(initial+sense*a), .5*sense*b
            # Orthogonal arc states with the indicated mean sign reproduce
            # the diagonal terms and the signed swap interference.
            probs = np.zeros(len(P))
            for i,j in product(range(len(P)),repeat=2):
                u,v = np.sqrt(P[i,j])*x[i], np.sqrt(P[j,i])*y[j]
                w = (1+signs[i,j])/2
                probs[i] += w*((u+v)**2).sum()+(1-w)*((u-v)**2).sum()
            yield t,sense,probs



def unnormalized(P,mu,ts,spectators,dephased):
    # Use the shared positions themselves as free coordinates.
    trials = Counter()
    for k in range(spectators+1 if dephased else 1):
        scale = comb(spectators,k)/2**spectators if dephased else 1.
        signs = np.ones_like(P)
        for i in range(4):
            signs[i,i^3] = 1-2*k/spectators
        init = np.diag(np.sqrt(mu)) if dephased else np.sqrt(mu[:,None])
        for t,z,probs in arcs(P,init,signs,ts):
            for i,p in enumerate(probs):
                trials[t,z,i] += p*scale
    for t in ts:
        assert abs(sum(trials[t,z,i] for z in (-1,1) for i in range(4))-1) < 1e-11
    return trials


def whole_arc_check():
    # Direct application of the row reflection including every hold direction,
    # followed by the swap, without reducing to syndrome blocks.
    comparisons = 0
    for h in (1,2,3):
        N = 1<<(h+2)
        syn = np.array([x%4 for x in range(N)])
        delta = [1,2]+[3^(4<<i) for i in range(h)]
        ts = (1,2,3,4,7,13)
        for d in (0,31):
            mu,P = kernels(d)
            # Same transition totals as the full case, spread over h
            # representatives in the translation preserving control.
            K = np.zeros((N,N))
            for x in range(N):
                K[x,x] = P[x%4,x%4]
                for a in delta:
                    K[x,x^a] = P[x%4,(x^a)%4]/(h if a>2 else 1)
            assert np.max(abs(K.sum(axis=1)-1)) < 1e-14
            J = np.sqrt(K[:,:,None])
            for dephase in (False,True):
                p = np.sqrt(mu[syn]/2**h)
                init = np.diag(p) if dephase else p[:,None]
                ref = J*init[:,None,:]
                current = ref.copy()
                trial = unnormalized(P,mu,ts,h,dephase)
                for t in range(1,1+max(ts)):
                    current = (2*J*(J*current).sum(axis=1,keepdims=True)-current).swapaxes(0,1)
                    if t not in ts:
                        continue
                    for z in (-1,1):
                        y = ((ref+z*current)**2).sum(axis=(1,2))/4
                        for j in range(4):
                            assert np.max(abs(y[syn==j]-trial[t,z,j]/2**h)) < 1e-13
                            comparisons += 1
    print("matched direct retained-work histories",comparisons)


def test(p):
    for damage in (0,31):
        mu,P = kernels(damage)
        print('direct',damage,mu@p)
        for diagonal in (False,True):
            ts = (1,3,7,32,63,128)
            data = unnormalized(P,mu,ts,59,diagonal)
            for t in ts:
                probs = np.array([data[t,-1,i] for i in range(4)])
                assert min(p)-1e-14 <= (probs@p)/probs.sum() <= max(p)+1e-14
                if t in (3,63):
                    print(damage,'diagonal' if diagonal else 'pure',t,'minus, pass and minus, conditional',
                          probs.sum(),probs@p,(probs@p)/probs.sum())


if __name__=="__main__":
    whole_arc_check()
    for decorated in (False,True):
        pay=sectors(decorated)
        test(pay)
