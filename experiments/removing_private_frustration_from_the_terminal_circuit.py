"""Exact native gadget projection, residual gauge, and virtual replica checks."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import prod

from coherent_current_sectors_for_the_terminal_sign import boundary, cut, parity


def local_paths(spec):
    next_site = 3
    edges = []
    for uv,paths in zip(((0,1),(0,2),(1,2)),spec):
        for length in paths:
            path = [uv[0],*range(next_site,next_site+length-1),uv[1]]
            next_site += length-1
            edges.extend(zip(path,path[1:]))
    return next_site,edges


def project(spec,t):
    n,edges = local_paths(spec)
    sums, counts = Counter(),Counter()
    for f in range(1<<len(edges)):
        b = boundary(f,edges)
        if b<8:
            sums[b] += (-t)**f.bit_count()
            counts[b] += 1
    assert set(counts)=={0,3,5,6} and len(set(counts.values()))==1
    table = []
    for x in range(8):
        w = sum(prod(1-t*(-1)**parity(word & ((1<<u)^(1<<v))) for u,v in edges)
                for word in range(x,1<<n,8))/(1<<(n-3))
        assert w==sum(weight*(-1)**parity(b&x) for b,weight in sums.items())
        table.append(w/sums[0])
    coeff = {b:z/sums[0] for b,z in sums.items()}
    a,b,c = (abs(coeff[x]) for x in (3,5,6))
    squared = (a*b/c,a*c/b,b*c/a)
    assert all(0<r<1 for r in squared)
    assert all(squared[i]*squared[j]==coeff[1<<i|1<<j]**2 for i,j in combinations(range(3),2))
    return table,coeff


def localword(x,sites):
    return sum(((x>>i)&1)<<j for j,i in enumerate(sites))


def main():
    t = F(1,3)
    first = project([(1,),(1,),(1,)],t)
    second = project([(1,),(2,2,2),(2,2,2)],t)
    sites = [(0,1,2),(0,2,3)]
    factors = [first,second]
    prongs = [(i,4+g) for g,scope in enumerate(sites) for i in scope]
    edges = prongs+[(1,3)]
    D = (1<<1)|(1<<3)
    sectors = [[],[]]
    for f in range(1<<len(edges)):
        h = boundary(f,edges)
        if h in (0,D):
            v = prod(chart[(f>>(3*g))&7] for g,(_,chart) in enumerate(factors))
            if f>>6:
                v *= -t
            sectors[int(h!=0)].append((f,v))
    denom = sum(v*v for s in sectors for _,v in s)
    cuts = {cut(x,edges) for x in range(64)}
    assert len(cuts)==32
    pi = F(0)
    all_spin = range(16)
    # Compute the explicit relative-spin normalizer. Keep only the pinned pair.
    relative = {}
    for w in all_spin:
        if not parity(w&D):
            mass = 1+t*t*(-1)**parity(w&D)
            for scope,(_,chart) in zip(sites,factors):
                u = localword(w,scope)
                mass *= sum(c*c*(-1)**parity(h&u) for h,c in chart.items())
            relative[w] = mass
    rel_Z = sum(relative.values())
    conditional = {}
    for g,((table,_),scope) in enumerate(zip(factors,sites)):
        for x,w in product(all_spin,relative):
            l,r = localword(x,scope),localword(x^w,scope)
            weights = [table[l^a]*table[r^a] for a in range(8)]
            conditional[g,x,w] = [v/sum(weights) for v in weights]
    tested = 0
    for y in range(128):
        A,B = [sum(v*(-1)**parity(y&f) for f,v in s) for s in sectors]
        word_weights = []
        for x in all_spin:
            w = 1-t*(-1)**(parity(x&D)^(y>>6))
            for g,((table,_),scope) in enumerate(zip(factors,sites)):
                w *= table[localword(x,scope)^((y>>(3*g))&7)]
            word_weights.append(w)
        assert A==sum(word_weights)/16
        assert B==sum(w*(-1)**parity(x&D) for x,w in enumerate(word_weights))/16
        if y in cuts:
            pi += (A*A+B*B)/(128*denom)
        for b in (0,1):
            expected = (A+(-1)**b*B)**2/(256*denom)
            simulate = F(0)
            for w,mass in relative.items():
                for x in all_spin:
                    if parity(x&D)!=b:
                        continue
                    # Negative physical connector sign stays in both replica factors.
                    edge = (1-t*(-1)**(parity(x&D)^(y>>6)))**2/(2*(1+t*t))
                    sample = edge*prod(conditional[g,x,w][(y>>(3*g))&7] for g in (0,1))
                    simulate += mass*sample/(16*rel_Z)
            assert expected == simulate
            tested += 1
    r = 2
    A,B = [sum(v for _,v in s) for s in sectors]
    assert pi==(A*A+B*B)/(2**r*denom)
    kappa = min(min(table)/max(table) for table,_ in factors)
    assert pi >= (min(kappa,1-t)**2/4)**r/2
    # Check the stated density base and numerical part of the coefficient bounds.
    assert (F(5,27)**2)/(F(3,29))<1 and 2*F(49,81)**10<1
    print(f'Four local current fibres per gadget, including a mixed-parity parallel-path gadget; '
          f'{tested} exact virtual sign/flag probabilities; gauge mass {float(pi):.6f}.')


if __name__ == '__main__':
    main()
