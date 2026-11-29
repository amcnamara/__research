"""Compress the repeated guarded-clause state to histograms on 16 symbols at a supplied raw loss."""

from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement, product
from math import factorial, prod

from sympy import Matrix, Rational, SparseMatrix, diag, eye, kronecker_product, zeros

from contextual_plane_relaxation import square_contexts
from reading_simultaneous_classical_sectors_of_supplied_measurements import strictly_positive


def one_pair(loss):
    contexts=square_contexts()
    counts=Counter()
    for _,_,matrices,_ in contexts[:3]:
        for p in matrices:
            counts[p]+=8
    for _,_,matrices,_ in contexts:
        counts[matrices[0]]+=8
    active=456*eye(16)
    for p,n in counts.items():
        op=Matrix(4,4,p)
        active+=n*(eye(16)+kronecker_product(op,op))/2
    return (1-loss)*eye(16)+loss*active/576


def parity_zero_blocks(loss):
    sites=[(a,b,a^b) for a,b in product(range(4),repeat=2)]
    g=one_pair(Rational(loss))
    if not 0<=loss<=1:
        raise ValueError("the supplied raw loss must be in [0,1]")
    blocks=[]
    for i,j in combinations(range(3),2):
        k=3-i-j
        h=Matrix(16,16,lambda r,s:g[4*sites[r][i]+sites[r][j],4*sites[s][i]+sites[s][j]]
                 if sites[r][k]==sites[s][k] else 0)
        assert min(h)>=0 and h==h.T
        blocks.append(h)
    return blocks


def histogram_operator(blocks,copies):
    """Each coordinate of a column is the coefficient of an output monomial."""
    if copies<1:
        raise ValueError("expected at least one copy")
    size=blocks[0].rows
    names=list(combinations_with_replacement(range(size),copies))
    index={h:i for i,h in enumerate(names)}
    counts=[factorial(copies)//prod(factorial(v) for v in Counter(h).values()) for h in names]
    entries=defaultdict(int)
    for block in blocks:
        columns=[[(i,block[i,j]) for i in range(size) if block[i,j]] for j in range(size)]
        for j,h in enumerate(names):
            coeffs={():1}
            for letter in h:
                updated=defaultdict(int)
                for seq,weight in coeffs.items():
                    for i,b in columns[letter]:
                        updated[tuple(sorted((*seq,i)))]+=b*weight
                coeffs=updated
            for out,weight in coeffs.items():
                entries[index[out],j]+=weight/len(blocks)
    return names,counts,SparseMatrix(len(names),len(names),entries)


def near_optimal_amplitudes(operator,counts,tolerance):
    """Return rational coefficients on uniform orbit averages and a certified eigenvalue interval."""
    n=len(counts)
    gram=diag(*(Rational(1,c) for c in counts))
    ident=eye(n)
    low,high=Rational(0),Rational(2)
    tolerance=Rational(tolerance)
    if tolerance<=0:
        raise ValueError("positive tolerance required")
    while n*(high-low)>tolerance:
        mid=(low+high)/2
        if strictly_positive(gram*(mid*ident-operator)):
            high=mid
        else:
            low=mid
    inverse=(high*ident-operator).inv(method="DM")
    best_value=None
    for col in range(n):
        v=inverse[:,col]
        value=(v.T*gram*operator*v)[0]/(v.T*gram*v)[0]
        if best_value is None or value>best_value:
            best_value,best=value,v
    assert min(best)>=0 and best_value>=high-tolerance
    return best,best_value,(low,high)
