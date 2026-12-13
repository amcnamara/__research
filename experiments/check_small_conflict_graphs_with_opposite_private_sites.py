"""Small exact graphs for the opposite-private group recursion."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from random import Random

from reading_two_private_sites_on_remote_prism_hubs import DEPTH, identify, joint


def exercise(key,rng,trace,discount=0):
    K,a,b,c,x,y = key
    n = K+3*(K==10)
    common = list(range(9,9+n))
    other = list(range(9+n,9+max(6,n)))
    w = {i:F(1) for i in range(9+n+len(other))}
    for i in other+[j+4 for j in (0,1) if discount>>j&1]:
        w[i] = F(1,2)
    adj = {i:set() for i in w}

    def edge(i,j,optional=False):
        if optional and (len(adj[i])>=6 or len(adj[j])>=6):
            return
        adj[i].add(j)
        adj[j].add(i)

    for i,j in ((0,1),(2,4),(3,5),(6,7),(7,8),(8,6)):
        edge(i,j)
    for i,j in product((2,3),common+other):
        edge(i,j)
    for i in common[:a+c]:
        edge(0,i)
    for i in common[a:a+c+b]:
        edge(1,i)
    for r,bits in enumerate((x,y)):
        for j in (0,1):
            if bits>>j&1:
                edge(r,4+j)
    for i in (4,5,0,1):
        edge(i,rng.randrange(6,9),True)
    if rng.randrange(2):
        edge(4,5)
    for i in common:
        for j in rng.sample(range(4,9),2):
            edge(i,j,True)
    # Bring both private degrees to six, including patterns with no
    # root incidence. The added leaves are units.
    add = {i:6-len(adj[i]) for i in (4,5)}
    for i,missing in add.items():
        for _ in range(missing):
            j = len(w)
            w[j] = F(1)
            adj[j] = set()
            edge(i,j)
    assert all(len(adj[i])<=6 for i in w if i not in (2,3))
    hubs = identify(w,adj,(0,1))
    assert hubs==(2,3,4,5)
    assert len(adj[0]&adj[1]&adj[2]&adj[3])==c
    count = marked = 0
    # All contacts outside the core of nine are independent
    # conditional on the assignments in that core.
    for bits in product(range(2),repeat=9):
        on = {j for j,k in enumerate(bits) if k}
        if any(adj[j]&on for j in on):
            continue
        free = sum(not (on&adj[j]) for j in common)
        weight = 2**free*(2 if bits[2] or bits[3] else 3)**len(other)
        weight *= 2**sum(add[v] for v in (4,5) if v not in on)
        weight *= 2**sum(w[v]<1 and v not in on for v in (4,5))
        count += weight
        if not any(bits[:2]):
            marked += weight
    truth = F(marked,count)
    scans = 0
    for h in (0,1,3,DEPTH+1):
        (lo,hi),nvis = joint(w,adj,(0,1),hubs,h,trace=trace)
        assert lo<=truth<=hi
        scans += nvis
    assert hi-lo<F(49999,100000)
    return scans


def main():
    rng = Random(908174)
    trace = Counter()
    scans = tests = 0
    for K in range(11):
        for x in range(4):
            for y in range(x+1):
                for c in range(6-max(x.bit_count(),y.bit_count())):
                    for a in range(6-x.bit_count()-c):
                        for b in range(6-y.bit_count()-c):
                            if a+b+c<=K:
                                scans += exercise((K,a,b,c,x,y),rng,trace)
                                tests += 1
    assert tests==3801
    print(tests,scans,sorted(trace.items()),flush=True)
    # Exercise the discounted-private fallbacks too. In particular
    # deleting both private incidences leaves degrees six at K=0.
    for K in (0,2,5,10):
        for disc in (1,2,3):
            for x,y in product(range(4),repeat=2):
                scans += exercise((K,K//3,0,0,x,y),rng,trace,disc)
                tests += 1
    assert tests==3993
    print(tests,scans,"including discounts")
    assert trace[0,2] and trace[2,2] and trace[1,1] and trace[3,0]


if __name__=="__main__":
    main()
