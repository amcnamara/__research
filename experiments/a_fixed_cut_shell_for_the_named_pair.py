"""Check the exact bath-occupancy ratios and the two anchor-shell comparisons."""

from fractions import Fraction
from itertools import combinations,product
from math import comb,log
from random import Random


def check_graph(n,edges,K):
    count=[[0]*(len(edges)+1) for _ in range(2)]
    for s in product((-1,1),repeat=n):
        k=sum(s[a]!=s[b] for a,b in edges)
        count[s[0]!=s[-1]][k]+=1
    def stats(j,table):
        mass=sum(w*comb(K,j-k) for k,w in enumerate(table))
        cut=sum(w*comb(K-1,j-k-1) for k,w in enumerate(table))
        return mass,Fraction(cut,mass)
    center,high=K//2,2*K//3
    initial=[stats(center,t) for t in count]
    old=initial
    telescoped=1
    for j in range(center,high):
        new=[stats(j+1,t) for t in count]
        for (z,p),(zz,pp) in zip(old,new):
            assert Fraction(zz,z)==(1-p)/pp
        telescoped*=((1-old[0][1])/(1-old[1][1]))*(new[1][1]/new[0][1])
        old=new
    assert telescoped*Fraction(initial[0][0],initial[1][0])==Fraction(old[0][0],old[1][0])
    canonical=[sum(w*2**k for k,w in enumerate(t)) for t in count]
    error=8*len(edges)*(len(edges)+1)/K
    assert abs(log(Fraction(initial[0][0],initial[1][0]))) <= error+1e-12
    assert abs(log(Fraction(old[0][0]*canonical[1],old[1][0]*canonical[0]))) <= error+1e-12
    return 2*(high-center)


if __name__=='__main__':
    rng=Random(361)
    checks=0
    for n in range(3,7):
        pairs=list(combinations(range(n),2))
        for _ in range(4):
            edges=rng.sample(pairs,rng.randint(1,min(7,len(pairs))))
            checks+=check_graph(n,edges,120)
    print(f"{checks} exact adjacent pinned-shell ratios and 32 anchor-shell comparisons passed.")
