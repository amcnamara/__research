"""Universal field tapes tested before seeing an ordered guard instance."""
from itertools import product
from random import Random

from a_short_fair_clock_for_ordered_guard_syndromes import (
    OrbitEvaluation, parameters, point, squares, tower)
from one_guard_readouts_by_binary_group_products import Algebra, Evaluation, accepts
from inserting_unary_guards_between_ordered_polar_planes import solver


def bilinear(r,s,M):
    rows=[(((M>>(i*s))&((1<<s)-1))<<r,0) for i in range(r)]
    return rows+[(0,1)]*s,[((1<<r)-1,0)]


def attack(r,s,d,tapes,mul):
    columns=[sum(mul(T[i],T[r+j])<<(a*d) for a,T in enumerate(tapes))
             for i in range(r) for j in range(s)]
    relations=solver(columns)[1]
    if not relations:
        return r*s,None
    M=relations[0]
    i,j=divmod((M&-M).bit_length()-1,s)
    assert accepts(*bilinear(r,s,M),(1<<i)|(1<<(r+j)))
    return r*s-len(relations),M


def packed(r,s,d):
    for i in range(r):
        for j in range(0,s,d):
            T=[0]*(r+s)
            T[i]=1
            for h in range(min(d,s-j)):
                T[r+j+h]=1<<h
            yield T


def repeated():
    def chain(n,start):
        return [(1<<(i+1),0) for i in range(start,n-1)]+[(0,1)]
    def compare(rows,tests,d,tapes):
        N=sum(accepts(rows,tests,x) for x in range(1<<len(rows)))
        H=sum(Evaluation(rows,tests,T,d).witness() is not None for T in tapes)
        return N,H

    def geometric(d,offsets):
        mul=Algebra(0,d).mul
        for a,b,c in product(range(1<<d),range(1<<d),offsets):
            T=[]
            for _ in range(12):
                T.append(a^c)
                a=mul(a,b)
            yield T

    first=compare([(8,0),(4,0),(0,1),(0,1)]+chain(12,4),[(3,0),(16,0)],
                  6,geometric(6,[0]))
    M=sum(1<<(3*i+j) for i in range(3) for j in range(3) if i!=j)
    rows,tests=bilinear(3,3,M)
    second=compare(rows+chain(12,6),tests+[(64,0)],4,geometric(4,range(16)))
    mul=Algebra(0,6).mul
    third=compare([(0,1)]*12,[(65,0)],6,
                  (list(squares(x,12,mul)) for x in range(64)))
    fourth=compare(chain(12,0),[(1,0)],6,([a]*12 for a in range(64)))
    assert (first,second,third,fourth)==((4,0),(12,0),(2048,0),(1,63))
    print('attainable words and surviving tapes',first,second,third,fourth,flush=True)


def limits():
    r,s,d=3,4,2
    tapes=list(packed(r,s,d))
    assert attack(r,s,d,tapes,Algebra(0,d).mul)==(12,None)
    for j in range(len(tapes)):
        shortened=tapes[:j]+tapes[j+1:]
        rank,M=attack(r,s,d,shortened,Algebra(0,d).mul)
        assert rank==10 and M
        assert not any(Evaluation(*bilinear(r,s,M),T,d).out[1] for T in shortened)
    for M in range(1,1<<(r*s)):
        assert any(Evaluation(*bilinear(r,s,M),T,d).witness() is not None for T in tapes)
    print('packed tapes',len(tapes),'nonzero matrices',(1<<(r*s))-1,flush=True)
    r=s=16
    d=7
    rng=Random(37)
    tapes=[[rng.getrandbits(d) for _ in range(r+s)] for _ in range(36)]
    rank,M=attack(r,s,d,tapes,Algebra(0,d).mul)
    assert rank<=252 and M
    assert all(Evaluation(*bilinear(r,s,M),T,d).witness() is None for T in tapes)
    assert any(Evaluation(*bilinear(r,s,M),T,d).witness() is not None
               for T in packed(r,s,d))
    print('arbitrary list',len(tapes),'rank',rank,'terms',M.bit_count(),flush=True)


def orbit():
    n=64
    d,r=parameters(n)
    mul=tower(d)
    tapes=[list(squares(point(d,r,a),n,mul)) for a in range(3)]
    rank,M=attack(n//2,n//2,d,tapes,mul)
    assert rank<=3*d<n*n//4 and M
    rows,tests=bilinear(n//2,n//2,M)
    assert all(OrbitEvaluation(rows,tests,a).witness() is None for a in range(3))
    # Test further seeds as a positive control only.
    hits=[a for a in range(3,9) if OrbitEvaluation(rows,tests,a).witness() is not None]
    assert hits
    print('initial orbit tapes',n,d,r,'rank',rank,'terms',M.bit_count(),
          'later hits',hits,flush=True)


if __name__=='__main__':
    repeated()
    limits()
    orbit()
