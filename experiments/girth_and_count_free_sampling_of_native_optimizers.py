"""Enumerate the collision-corrected mixture and inspect odd/even graph covers."""

from collections import Counter, deque
from fractions import Fraction
from itertools import product


def source_loss(s, clauses):
    return sum(len({s[abs(l)-1] ^ (l < 0) for l in row}) == 1 for row in clauses)


def exact_trials():
    tested = collisions = 0
    words = list(product((0, 1), repeat=3))
    tables = [[(1, 2, 3)], [(1, 2, 3), (-1, 2, 3)],
              [(1, 2, 3), (-1, 2, 3), (1, -2, 3)],
              [(1, 2, 3), (-1, 2, 3), (1, -2, 3), (1, 2, -3)]]
    for clauses in tables:
        loss = {s:source_loss(s, clauses) for s in words}
        optimum = min(loss.values())
        best = [s for s in words if loss[s] == optimum]
        counts = Counter(a == b for a,b in product(best, repeat=2))
        collision = Fraction(counts[True], len(best)**2)
        assert collision == Fraction(1, len(best))
        collisions += len(best)**2
        # Three data sites per literal define unique majority charts. Use a toy
        # energy with integer source spacing four and a nonconstant defect loss.
        n, sites, spacing = 3,9,4
        r = Fraction(1,4)
        atom_scale = 2*len(best)*(1+r)**sites
        total = Fraction(0)
        for x in product((0,1), repeat=sites):
            s = tuple(int(sum(x[i:i+3]) >= 2) for i in range(0,sites,3))
            defects = [j for j in range(sites) if x[j] != s[j//3]]
            penalties = sum(2+(j%2) for j in defects)
            k_gap = -spacing*(loss[s]-optimum) - penalties
            site_proposal = r**len(defects)/(1+r)**sites
            acceptance = Fraction(1,2**penalties)/r**len(defects)
            if loss[s] == optimum:
                branch = Fraction(1, 2*len(best))
            else:
                branch = Fraction(1, 2**(n+1))
                acceptance *= collision*Fraction(2**n,2**(spacing*(loss[s]-optimum)))
            assert 0 < acceptance <= 1
            atom = branch*site_proposal*acceptance
            assert atom*atom_scale == Fraction(1,2**(-k_gap))
            total += atom
            tested += 1
        assert total >= 1/(2*(1+r)**sites)
    return tested,collisions


def girth(graph):
    shortest = len(graph)+1
    for start in graph:
        distances = {start:0}
        parent = {start:None}
        work = deque([start])
        while work:
            node = work.popleft()
            for other in graph[node]:
                if other not in distances:
                    distances[other] = distances[node]+1
                    parent[other] = node
                    work.append(other)
                elif parent[node] != other:
                    shortest = min(shortest,distances[node]+distances[other]+1)
    return shortest


def cover_controls():
    for n in range(3,19):
        ring = {i:[(i-1)%n,(i+1)%n] for i in range(n)}
        cover = {(i,k):[(j,1-k) for j in ring[i]] for i in ring for k in range(2)}
        assert girth(cover) == (2 if n%2 else 1)*girth(ring)
        for vertex in cover:
            assert [x for x,k in cover[vertex]] == ring[vertex[0]]
    return 16


if __name__ == '__main__':
    print('Exact full-law atoms, optimum-pair collision outcomes:', *exact_trials())
    print('Double cover girth and incidence comparisons:', cover_controls())
