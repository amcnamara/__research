"""Check real-count accuracy and build matchings without computing a witness."""
from fractions import Fraction
from itertools import combinations, product
from random import Random

from reading_native_signs_from_matching_counts_modulo_three import omission_counts


def tree_omissions(base,rows,L,allowed):
    n=1+max(max(row) for row in rows)
    parent={0:None}
    queue=[0]
    flip_edges={}
    used=set()
    omissions=[next(iter(allowed.get(i,range(3)))) for i in range(len(rows))]
    for u in queue:
        for c,row in enumerate(base):
            if u not in row:
                continue
            for v in row:
                if v in parent:
                    continue
                b=next(i for i in range(c*L,(c+1)*L) if i not in used and i not in allowed)
                used.add(b)
                parent[v]=u
                flip_edges[v]=b
                omissions[b]=row.index(u)
                queue.append(v)
    assert len(parent)==n
    synd=[0]*n
    for i,row in enumerate(rows):
        for v in row:
            synd[v]^=1
        synd[row[omissions[i]]]^=1
    for v in reversed(queue[1:]):
        if synd[v]:
            u=parent[v]
            b=flip_edges[v]
            omissions[b]=rows[b].index(v)
            synd[u]^=1
            synd[v]=0
    assert not any(synd)
    assert all(omissions[i] in choices for i,choices in allowed.items())
    return omissions


def bound_controls():
    n=6
    L=2*n
    base=[(0,1,2),(2,3,4),(1,4,5)]
    probes=[(1,0,3),(4,0,3)]
    rows=[r for r in base for _ in range(L)]+probes
    B=len(base)*L
    rng=Random(33)
    count=0
    for evidence in product(((0,1),(0,2)),repeat=2):
        initial={B+i:a for i,a in enumerate(evidence)}
        denominator=omission_counts(rows,initial)
        for t in range(n+1):
            for _ in range(5):
                restrictions=dict(initial)
                for i in rng.sample(range(B),t):
                    restrictions[i]=(rng.randrange(3),)
                numerator=omission_counts(rows,restrictions)
                scale=Fraction(3**(B-t)*4,1<<(n-1))
                assert abs(numerator/scale-1)<=Fraction((1<<(n-1))-1,3**(L-t))
                ideal=Fraction(1,3**t)
                err=Fraction((1<<(n-1))-1,3**n)
                assert (1-err)/(1+err)<=Fraction(numerator,denominator)/ideal<=(1+err)/(1-err)
                matching=tree_omissions(base,rows,L,restrictions)
                for v in range(n):
                    assert sum(rows[i][j]==v for i,j in enumerate(matching))%2==sum(v in r for r in rows)%2
                count+=1
    return count


def rank_control():
    rows=[r for r in combinations(range(6),3) if r[0]<3<=r[-1]]
    for new,rank in (((0,2,4),2),((1,4,5),1),((1,2,3),0)):
        scores=[omission_counts(rows+[new],{0:[j]}) for j in range(3)]
        assert sum(scores[2]>a for a in scores[:2])==rank
        assert scores[0]%3==scores[1]%3!=scores[2]%3
        print(f'Additional row {new}: exact port counts {scores}')


if __name__=='__main__':
    print(f'{bound_controls()} real-count ratios, cylinder probabilities and parity matchings checked.')
    rank_control()
