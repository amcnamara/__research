"""Distance-cut bound and small layer transfers for a signed spin pair."""

from collections import deque
from fractions import Fraction
from itertools import combinations, product
from random import Random

from bipartite_bonds_for_the_named_spin_pair import direct


def cut_bound(n, edges, c, u, v):
    neighbors = [set() for _ in range(n)]
    for a,b in edges:
        neighbors[a].add(b)
        neighbors[b].add(a)
    d = {u:0}
    queue = deque([u])
    while queue:
        a = queue.popleft()
        for b in neighbors[a] - d.keys():
            d[b]=d[a]+1
            queue.append(b)
    bound = 1
    for j in range(d.get(v,0)):
        size = sum({d.get(a),d.get(b)} == {j,j+1} for a,b in edges)
        bound *= 1-c**size
    return bound if v in d else 0


def layer_correlation(width, layers, q):
    states = list(product((-1,1),repeat=width))
    def inside(s):
        return q**sum(a!=b for a,b in combinations(s,2))
    tab = {s:inside(s) if s[0]==1 else 0 for s in states}
    for _ in range(layers-1):
        tab = {t:inside(t)*sum(z*q**sum(a!=b for a,b in zip(s,t)) for s,z in tab.items())
               for t in states}
    return sum(t[0]*z for t,z in tab.items())/sum(tab.values())


def main():
    rng = Random(1837)
    count = 0
    for n in range(3,8):
        pairs = list(combinations(range(n),2))
        for _ in range(12):
            edges = rng.sample(pairs,rng.randrange(1,len(pairs)+1))
            c = rng.choice((Fraction(1,2),Fraction(3,4),Fraction(4,5)))
            corr = direct(n,edges,c,(0,n-1))[1]
            assert abs(corr)<=cut_bound(n,edges,c,0,n-1)
            count+=1
    tests=0
    for width,layers in ((2,2),(2,4),(3,3)):
        q=Fraction(1,16)
        edges=[(i*width+a,i*width+b) for i in range(layers)
               for a,b in combinations(range(width),2)]
        edges.extend((i*width+a,(i+1)*width+a) for i in range(layers-1) for a in range(width))
        # Equal weights scaled out of direct(), which charges equality by 1/q.
        expected=direct(width*layers,edges,1/q,(0,(layers-1)*width))[1]
        assert expected==layer_correlation(width,layers,q)
        tests+=1
    print(f"{count} exact distance-shell estimates and {tests} layer transfers passed.")


if __name__=='__main__':
    main()
