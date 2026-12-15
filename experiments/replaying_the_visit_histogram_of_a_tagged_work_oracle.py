"""Replay an averaged controlled oracle using only entries on the visited set.

Enumeration below audits every next choice. The classical trial in the
argument follows only one of the alternatives with its computed probability.
"""
from collections import defaultdict
from itertools import product

import numpy as np

from training_without_inverting_a_mixer_that_relabels_its_work import (
    close, norm, unit
)


def check(seed,d=4,Q=3):
    rng=np.random.default_rng(seed)
    pi=rng.permutation(d)
    # An arbitrary coherent two-dimensional payload per work address.
    entries={i:(pi[i],unit(rng,2)) for i in range(d)}
    n=4*d
    gates=[unit(rng,n) for _ in range(Q+1)]
    zero=gates[0][:,0]
    columns=[]
    transitions=0
    max_paths=0

    def reconstruct(hist,t,known):
        nonlocal max_paths
        assert set(known)==set(np.flatnonzero(hist))
        labels=(-1,*known)
        vec=np.zeros(n,complex)
        kept=0
        for path in product(labels,repeat=t):
            if tuple(path.count(i) for i in range(d))!=hist:
                continue
            v=zero
            for pos,i in enumerate(path):
                w=np.zeros((2,d,2),complex)
                a=v.reshape(2,d,2)
                if i<0:
                    w[0]=a[0]
                else:
                    y,r=known[i]
                    w[1,y]=r@a[1,i]
                v=gates[pos+1]@w.ravel()
            kept+=1
            vec+=v
            if t==Q:
                columns.append(v)
        max_paths=max(max_paths,kept)
        return vec

    # Integrate the entire Markov kernel for the check. Each path has
    # access only to the responses it requests on that path.
    frontier={(0,)*d:1.}
    combined=np.zeros((n,n),complex)
    for t in range(Q+1):
        following=defaultdict(float)
        for hist,weight in frontier.items():
            values={i:entries[i] for i in np.flatnonzero(hist)}
            assert len(values)<=t
            v=reconstruct(hist,t,values)
            close(weight,norm(v))
            if t==Q:
                combined+=weight*np.outer(v,v.conj())/norm(v)
                continue
            view=v.reshape(2,d,2)
            probabilities=[norm(view[0])]+[norm(y) for y in view[1]]
            close(sum(probabilities),weight)
            for idx,p in enumerate(probabilities):
                # Only after making this choice would one ask for
                # entries[idx-1], if active and not already known.
                k=list(hist)
                if idx:
                    k[idx-1]+=1
                following[tuple(k)]+=weight*p/norm(v)
                transitions+=1
        frontier=following
    roots=np.exp(2j*np.pi*np.arange(d)/d)
    powers=roots[np.array(list(product(range(d),repeat=d)))]
    x=np.broadcast_to(zero,(len(powers),n)).copy()
    for gate in gates[1:]:
        view=x.reshape(len(x),2,d,2)
        out=view.copy()
        for i,(y,r) in entries.items():
            out[:,1,y,:]=(view[:,1,i,:]@r.T)*powers[:,i,None]
        x=out.reshape(len(x),n)@gate.T
    expected=x.T@x.conj()/len(x)
    close(combined,expected)
    incoherent=np.array(columns).T@np.array(columns).conj()
    close(np.trace(incoherent),1)
    tv=np.abs((incoherent-expected).diagonal()).sum()/2
    trace=np.abs(np.linalg.eigvalsh(incoherent-expected)).sum()/2
    assert tv>.01
    print(seed,"transitions",transitions,"paths",len(columns),"maximum",max_paths,
          "measuring every index would cost",round(tv,7),round(trace,7))


if __name__=="__main__":
    for s in [0,1,2,3]:
        check(s)
