"""Exact tests of the two current sectors, virtual sign qubit and replica simulation."""

from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import prod

from preparing_biased_sections_through_random_cluster_bonds import roots


def parity(x):
    return x.bit_count() % 2


def boundary(f, edges):
    ans = 0
    for e,(i,j) in enumerate(edges):
        if f>>e & 1:
            ans ^= (1<<i) ^ (1<<j)
    return ans


def cut(x, edges):
    return sum(parity(x & ((1<<i)^(1<<j)))<<e for e,(i,j) in enumerate(edges))


def check(n,edges,terminals,odd_cycles):
    m = len(edges)
    D = sum(1<<i for i in terminals)
    t = Q(1,3)
    def currents(b):
        return [f for f in range(1<<m) if boundary(f,edges)==b]
    sectors = [currents(0),currents(D)]
    # Joint bond/current weights, with the terminal posterior normalized afterwards.
    p = 2*t/(1+t)
    fk_mass,connected = 0,0
    for b,sector in enumerate(sectors):
        counts = Counter()
        for A in range(1<<m):
            comps = roots(n,[edge for e,edge in enumerate(edges) if A>>e & 1])
            mass = p**A.bit_count()*(1-p)**(m-A.bit_count())*2**len(set(comps))
            compatible = [f for f in sector if not f&~A]
            if not b:
                fk_mass += mass
                if comps[terminals[0]]==comps[terminals[1]]:
                    connected += mass
            if compatible:
                assert len(compatible)==2**(A.bit_count()-n+len(set(comps)))
                for f in compatible:
                    counts[f] += mass/len(compatible)
        ratio = counts[sector[0]]/t**sector[0].bit_count()
        assert all(counts[f]==ratio*t**f.bit_count() for f in sector)
    normalization = sum(t**(2*f.bit_count()) for sector in sectors for f in sector)
    spins = [(x,cut(x,edges)) for x in range(1<<n)]
    relative = [(x,e) for x,e in spins if not parity(x&D)]
    Zrel = sum(prod(1+t*t*(-1)**(e>>i&1) for i in range(m)) for x,e in relative)
    class_mass = 0
    signs = set()
    for y in range(1<<m):
        evals = [sum((-1)**parity(f&y)*t**f.bit_count() for f in sector) for sector in sectors]
        w = [prod(1+t*(-1)**((e^y)>>i&1) for i in range(m)) for x,e in spins]
        assert evals[0] == sum(w)/(1<<n)
        true = sum(a*(-1)**parity(x&D) for a,(x,e) in zip(w,spins))/sum(w)
        assert true == evals[1]/evals[0]
        if true:
            signs.add(true>0)
        if y==(1<<m)-1:
            assert connected/fk_mass>=abs(true)
        for b in (0,1):
            joint = (evals[0]+(-1)**b*evals[1])**2/(2**(m+1)*normalization)
            replica = Q(0)
            for tau,et in relative:
                wt = prod(1+t*t*(-1)**(et>>i&1) for i in range(m))/Zrel
                for x,ex in spins:
                    if parity(x&D)==b:
                        cond = prod(Q(1,2) if et>>i&1 else
                                    (1+(-1)**((ex^y)>>i&1)*2*t/(1+t*t))/2
                                    for i in range(m))
                        replica += wt*cond/(1<<n)
            assert joint == replica
            if all(parity(c&y) for c in odd_cycles):
                class_mass += joint
    assert signs=={False,True} and class_mass<=Q(1,2**len(odd_cycles))
    for sector in sectors:
        num = sum((-t)**f.bit_count() for f in sector)
        den = sum(t**f.bit_count() for f in sector)
        d = max(c.bit_count() for c in odd_cycles)
        assert abs(num/den)<=((1-t**d)/(1+t**d))**len(odd_cycles)
    return 1<<m


if __name__ == '__main__':
    # Two triangles share an articulation vertex; neither shares an edge.
    edges = [(0,1),(1,2),(2,0),(2,3),(3,4),(4,2)]
    cases = check(5,edges,(0,4),[7,56])
    print(f'{cases} signed Ising instances, both current charts and all {2*cases} '
          'joint replica probabilities verified.')
