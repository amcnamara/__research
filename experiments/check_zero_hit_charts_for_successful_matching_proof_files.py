"""File-dependent hit counts and disintegration of the random matching chart."""

from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from itertools import combinations, permutations, product
from math import comb, exp, factorial, log, perm, sqrt
from random import Random


def rook_numbers(n, board):
    """Place at most one rook per row, tracking occupied columns independently."""
    count={0:1}
    for i in range(n):
        following=count.copy()
        for used,weight in count.items():
            for j in range(n):
                if (board >> (n*i+j)) & 1 and not ((used>>j)&1):
                    k=used | (1<<j)
                    following[k]=following.get(k,0)+weight
        count=following
    return tuple(sum(c for m,c in count.items() if m.bit_count()==j) for j in range(n+1))


def rook_checks():
    rng=Random(5365)
    tested=0
    for n in range(1,7):
        boards = (range(1<<(n*n)) if n<=3 else
                  [rng.getrandbits(n*n) for _ in range(111)] +
                  [(1<<n)-1, sum(1<<(n*i+i) for i in range(n)),(1<<(n*n))-1])
        words=[sum(1<<(n*i+j) for i,j in enumerate(p)) for p in permutations(range(n))]
        for b in boards:
            d=Counter((w&b).bit_count() for w in words)
            rook=rook_numbers(n,b)
            for r in range(n+1):
                moment=sum(val*comb(j,r) for j,val in d.items() if j>=r)
                assert moment == rook[r]*factorial(n-r)
                for t in range(max(1,r),n+1):
                    # The free submatching is uniform among all injective sets of t positions.
                    counts=sum(val*comb(j,r)*comb(n-r,t-r) for j,val in d.items() if j>=r)
                    assert counts == comb(n,t)*factorial(n)*Fraction(comb(t,r)*factorial(r)*rook[r],perm(n,r)**2)
                    tested+=1
    return tested


def disintegration():
    checks=0
    disagreement=0
    for n in range(3,7):
        diag=sum(1<<(n*i+i) for i in range(n))
        full=(1<<(n*n))-1
        # The first two destructive sets partition the entire physical board.
        boards=(diag,full^diag,sum(1<<(n*i+j) for i,j in product(range(n),repeat=2) if i==0 or j==1))
        for t in range(1,n+1):
            charts=defaultdict(Counter)
            recorded=Counter()
            predicted=0
            orderings=tuple(permutations(range(n)))
            for p in orderings:
                fullword=sum(1<<(n*i+j) for i,j in enumerate(p))
                successful=tuple(j for j in range(3) if (p[0]+j)%3!=2)
                charged=[sum(1<<i for i,j in enumerate(p) if boards[k]>>(n*i+j)&1) for k in successful]
                least=min(m.bit_count() for m in charged)
                before=next(j for j,v in enumerate(charged) if v.bit_count()==least)
                predicted+=comb(n-least,t)
                for chosen in combinations(range(n),t):
                    r=sum(1<<i for i in chosen)
                    c=sum(1<<p[i] for i in chosen)
                    frozen=sum(1<<(n*i+j) for i,j in enumerate(p) if not ((r>>i)&1))
                    core=fullword^frozen
                    key=(r,c,frozen)
                    chart=charts[key]
                    chart['total']+=1
                    event=any(not a&r for a in charged)
                    least_avoided=not (r & charged[before])
                    assert not least_avoided or event
                    actual=any(not (core&boards[k]) for k in successful)
                    assert event==actual
                    recorded['least']+=least_avoided
                    recorded['any']+=event
                    chart['any']+=event
                    unionboard=0
                    for k in successful:
                        unionboard |= boards[k]
                    if event and core & unionboard:
                        disagreement+=1
                    checks+=1
            assert all(x['total']==factorial(t) for x in charts.values())
            assert predicted==recorded['least']<=recorded['any']==sum(x['any'] for x in charts.values())
            assert sum(x['total'] for x in charts.values())==len(orderings)*comb(n,t)
    assert disagreement>0
    return checks,disagreement


def bounds():
    inequalities=0
    for n in range(4,121):
        for t in range(1,n//2+1):
            for d in range(n//4+1):
                actual=comb(n-d,t)/comb(n,t)
                assert actual+1e-15 >= exp(-4*t*d/n)
                inequalities+=1
    # Exact finite scale check using an explicit candidate Rao coefficient 1/8.
    # This compares the algebraic balancing only. Rao's absolute c is unspecified.
    budgets=0
    for b in range(8,65):
        n=2**b
        for j in range(b):
            d=2**j
            t=min(n//2,(n//(128*d))**2)
            if t < 2:
                continue
            assert Fraction(4*t*d,n)**2 <= Fraction(t,1024)
            budgets+=1
    return inequalities,budgets


if __name__=='__main__':
    print("rook and partial-matching identities",rook_checks(),flush=True)
    print("complete file-dependent chart atoms and failed union replacements",disintegration(),flush=True)
    print("finite hypergeometric and exponent comparisons",bounds(),flush=True)
