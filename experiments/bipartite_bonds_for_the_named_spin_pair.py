"""Compare bipartite random-cluster and direct thermal endpoint readouts."""

from fractions import Fraction
from itertools import product
from random import Random


def bond_statistics(n, edges, c, terminals):
    plain = good = score = 0
    u,v = terminals
    for mask in range(1<<len(edges)):
        graph = [[] for _ in range(n)]
        for j,(a,b) in enumerate(edges):
            if mask>>j & 1:
                graph[a].append(b)
                graph[b].append(a)
        phase, component = {}, {}
        count, valid = 0, True
        for root in range(n):
            if root in phase:
                continue
            count += 1
            phase[root], component[root] = 1,root
            stack = [root]
            while stack:
                a = stack.pop()
                for b in graph[a]:
                    if b not in phase:
                        phase[b],component[b] = -phase[a],root
                        stack.append(b)
                    elif phase[b] == phase[a]:
                        valid = False
        j = mask.bit_count()
        w = (1-c)**j * c**(len(edges)-j) * 2**count
        plain += w
        if valid:
            good += w
            if component[u] == component[v]:
                score += w*phase[u]*phase[v]
    return good,score/good,good/plain


def direct(n,edges,c,pair):
    den = num = 0
    for s in product((-1,1),repeat=n):
        w = c**sum(s[a]==s[b] for a,b in edges)
        den += w
        num += w*s[pair[0]]*s[pair[1]]
    return den,num/den


def main():
    rng = Random(923)
    checks = 0
    for n in range(3,7):
        possible = [(i,j) for i in range(n) for j in range(i)]
        for _ in range(10):
            edges = rng.sample(possible,rng.randint(1,min(9,len(possible))))
            c = rng.choice((Fraction(1,2),Fraction(2,3),Fraction(3,4)))
            pair = (0,n-1)
            assert bond_statistics(n,edges,c,pair)[:2] == direct(n,edges,c,pair)
            checks += 1
    c = Fraction(1,2)
    tri = [(0,1),(1,2),(2,0)]
    two = tri+[(2,3),(3,4),(4,2)]
    _, corr, prob = bond_statistics(5,two,c,(0,4))
    assert corr == direct(3,tri,c,(0,2))[1]**2
    assert prob == bond_statistics(3,tri,c,(0,2))[2]**2
    assert prob <= (1-Fraction(1,3)**3)**2
    two += [(2,5),(5,6),(6,2)]
    assert direct(7,two,c,(0,4))[1]==corr
    print(f"{checks} exact bond/spin comparisons, articulation cancellation, and two "
          "edge-disjoint odd-cycle probability bounds passed.")


if __name__ == '__main__':
    main()
