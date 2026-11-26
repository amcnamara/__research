"""Local rank strata, finite field subspaces, and the finite homogeneous bias."""

from fractions import Fraction
from itertools import combinations, product


def auxiliary_count(s, p, q):
    count = 0
    for xs in product(range(4),repeat=s):
        if q and any(x & 2 for x in xs):
            continue
        ys = [y for y in range(4)
              if not (p and y & 1) and all(not ((x & y).bit_count() & 1) for x in xs)]
        count += len(ys)**s
    return count


def local_table(s):
    m = 1 << s
    return [[5*m*m-6*m+2,2*m*m-m],[2*m*m-m,m*m]]


def cut_count(edges,b):
    return sum(b[u]!=b[v] for u,v in edges)


def statistics(n,edges,s,repeats=1,check_bias=True):
    d = n+4*len(edges)*repeats
    m = 1 << s
    table = local_table(s)
    best = max(cut_count(edges,b) for b in product(range(2),repeat=n))
    strata = []
    saturated = total = 0
    for states in product(range(3),repeat=n):  # 1 = X, 0 = Y, 2 = empty
        empties = states.count(2)
        number = (m-1)**(n-empties)
        dimension = s*d - s*empties
        for u,v in edges:
            for i,j in ((u,v),(v,u)):
                p,q = int(states[i]==1),int(states[j]==0)
                dimension += repeats * int(not (p or q))
                if check_bias:
                    number *= table[p][q]**repeats
        strata.append(dimension)
        total += number
        if not empties:
            saturated += number
    assert max(strata) == s*d+repeats*best
    if check_bias:
        delta = max((sum(v in edge for edge in edges) for v in range(n)),default=0)
        assert saturated <= total
        assert Fraction(total,saturated) <= (1+Fraction(5**(2*repeats*delta),m-1))**n
        sam = table[0][1]**2
        dif = table[0][0]*table[1][1]
        predicted = (m-1)**n*sum(
            dif**(repeats*cut_count(edges,b))*sam**(repeats*(len(edges)-cut_count(edges,b)))
            for b in product(range(2),repeat=n))
        assert predicted==saturated
    return best,s*d-best*repeats


def points(q,n,edges):
    total = 0
    poly = 0
    directed = [[2,q+3],[1,2]]
    for b in product(range(2),repeat=n):
        prod_count = 1
        for u,v in edges:
            prod_count *= directed[b[u]][b[v]] * directed[b[v]][b[u]]
        total += prod_count
        k = cut_count(edges,b)
        poly += (q+3)**k * 4**(len(edges)-k)
    assert poly==total


if __name__=="__main__":
    for s in range(1,6):
        for p,q in product(range(2),repeat=2):
            assert auxiliary_count(s,p,q) == local_table(s)[p][q]
    tested = 0
    for n in (2,3,4):
        possible = list(combinations(range(n),2))
        for mask in range(1 << len(possible)):
            edges = [e for j,e in enumerate(possible) if mask >> j & 1]
            statistics(n,edges,2*(n-1))
            for q in (2,3,5): points(q,n,edges)
            tested += 1
    k33 = [(a,b) for a in range(3) for b in range(3,6)]
    prism = [(0,1),(1,2),(2,0),(3,4),(4,5),(5,3),(0,3),(1,4),(2,5)]
    ranks = [statistics(6,e,6) for e in (k33,prism)]
    assert ranks == [(9,243),(7,245)]
    print("literal auxiliary counts; graph strata; finite-field point polynomials",20,tested,3*tested)
    print("cut and geometric rank on K3,3 and prism; common slice/asymptotic subrank 252",ranks)
