"""Exhaust the tetrahedral parity code, all perfect local cuts, and path multiplicities."""

from collections import Counter
from itertools import combinations, product
from math import prod


def parity_program(rows, n):
    variables = []
    triangles = []
    for a,b,c in rows:
        p,q,s = [n+len(variables)+i for i in range(3)]
        variables.extend([(a,b),(b,c),(c,a)])
        triangles.extend([(a,b,p),(b,c,q),(c,a,s),(p,q,s)])
    return variables, triangles


def code_control():
    rows = [(0,1,2),(0,1,3),(1,2,3)]
    variables, triangles = parity_program(rows,4)
    odd_words = set()
    exact_words = set()
    for x in product(range(2),repeat=4+len(variables)):
        counts = [sum(x[i] for i in t) for t in triangles]
        if all(k%2 for k in counts):
            odd_words.add(x)
        if all(k==1 for k in counts):
            exact_words.add(x)
    predicted = {bits+tuple(int(bits[a]==bits[b]) for a,b in variables)
                 for bits in product(range(2),repeat=4)}
    assert predicted==odd_words
    assert {x[:4] for x in exact_words}=={z[:4] for z in predicted if all(sum(z[i] for i in r)==1 for r in rows)}
    return len(odd_words),len(exact_words)


def simple_control(rows, L):
    n=1+max(max(r) for r in rows)
    multiplicities={}
    for a,b in product(range(2),repeat=2):
        paths=Counter()
        for mid in product(range(2),repeat=L-1):
            chain=(a,)+mid+(b,)
            paths[sum(x!=y for x,y in zip(chain,chain[1:]))]+=1
        best=max(paths)
        assert (best,paths[best])==(L-1+int(a!=b),1 if a!=b else L)
        multiplicities[a,b]=best,paths[best]
    strata=Counter()
    sats=Counter()
    for z in product(range(2),repeat=n):
        # Mark the apex link at site zero; its first appearance stays direct.
        marked=False
        score=0
        lifts=1
        for row in rows:
            for a,b in combinations((n,)+row,2):
                left,right=int(a<n and z[a]),int(b<n and z[b])
                if {a,b}=={0,n} and not marked:
                    marked=True
                    score+=int(left!=right)
                else:
                    w,c=multiplicities[left,right]
                    score+=w
                    lifts*=c
        assert marked
        strata[score,z[0]]+=lifts
        if all(sum(z[i] for i in r)==2 for r in rows):
            sats[z[0]]+=1
    top=max(w for w,_ in strata)
    m=len(rows)
    assert top==4*m+(L-1)*(6*m-1)
    for b in range(2):
        assert strata[top,b]==sats[b]*L**(2*m-int(b==0))
    return top, [strata[top,i] for i in range(2)]


if __name__=='__main__':
    print("odd fiber and unique perfect source lifts",code_control())
    for L in (3,5,7):
        print("odd path length, optimum and anchored sector multiplicities",L,simple_control([(0,1,2),(1,2,3)],L))
