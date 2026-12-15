"""A dual certificate for five zeros on a particular row. No pair table supplied."""
from collections import Counter
from itertools import combinations
from math import lcm

from a_false_colour_with_nonnegative_symmetric_pairs import instance,tests
from excluding_a_forced_triple_by_nonnegative_pair_marginals import (
    Equalities,vector,subtract)
from sympy import Matrix,zeros


def extension(rows,dead):
    # Choose a rational basis of independent rows of the pair table.
    n = len(rows)
    A = [[int(i in r) for i in range(n)]+[-1] for r in rows]
    for j in sorted(dead):
        A.append([int(i==j) for i in range(n+1)])
    B,piv = Matrix(A).rref()
    free = sorted(set(range(n+1))-set(piv))
    X = zeros(n+1,len(free))
    for j,i in enumerate(free):
        X[i,j] = 1
        for row,k in enumerate(piv):
            X[k,j] = -B[row,i]
    return X,free



TERMS = (
    (6, 31, 17),(6, 45, 3),(7, 91, 24),(7, 95, 3),(7, 122, 24),
    (7, 124, 17),(9, 80, 10),(12, 42, 13),(12, 77, 14),(17, 80, 2),
    (18, 80, 10),(28, 80, 13),(33, 80, 17),(53, 80, 3),(65, 80, 2),
    (66, 80, 2),(71, 80, 8),(78, 93, 4),(80, 85, 9),(80, 100, 5),
    (80, 111, 2),(80, 112, 1),(80, 116, 7),(80, 137, 5),(93, 121, 27),
    (123, 126, 23),(124, 127, 26),
)


def check():
    R = tests(instance())
    # Do not delete 6 or 56. The initial zeros are only the direct conflicts.
    n = len(R)
    dead = {i for J in R if 1 in J for i in J}-{1}
    assert dead=={0,2,49,92,97,142}
    X,F = extension(R,dead)
    h = lcm(*(int(a.q) for a in X))
    B = [{j:int(t*h) for j,t in enumerate(row) if t} for row in X.tolist()]

    def entry(i,j):
        return vector(((min(a,b),max(a,b)),x*y) for a,x in B[i].items()
                      for b,y in B[j].items())

    eq = Equalities()
    for i in range(n):
        v = entry(i,i)
        subtract(v,entry(i,n),1)
        eq.add(v)
    for J in R:
        for i,j in combinations(J,2):
            eq.add(entry(i,j))
    goal = {}
    killed = set()
    for i,j,a in TERMS:
        assert 0<=i<j<n and a>0
        subtract(goal,entry(i,j),-a)
        if i==80 or j==80:
            killed.add(i+j-80)
    assert not eq.reduce(goal)
    scopes = [15,23,64,70,101]
    hist = Counter(i for j in scopes for i in R[j])
    odd = {i for i,v in hist.items() if v%2}
    assert odd=={17,66,71,100,111} and odd<=killed
    assert len(scopes)%2
    print("dimension, constraints, positive terms",len(F),len(eq.piv),len(TERMS))
    print("sum of five", [R[i] for i in scopes], "odd", sorted(odd))


if __name__=="__main__":
    check()
