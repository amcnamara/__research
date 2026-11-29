"""Simple critical-size hard clause tables and a finite small-boundary pseudoexpectation."""

from collections import Counter
from fractions import Fraction as F
from functools import reduce
from itertools import combinations, product
from math import ceil, isqrt
from operator import xor

from certified_moment_bounds_for_edited_ordinary_clauses import subset_masks


def prime(p):
    return p >= 2 and all(p % d for d in range(2,isqrt(p)+1))


def critical_parameters(clauses, density):
    names = {abs(v) for row in clauses for v in row}
    n, m = len(names), len(clauses)
    c = F(density)
    if n < 3 or c <= 0:
        raise ValueError("expected a proper instance and a positive target density")
    p = max(65537,m*m+1) | 1
    while not prime(p):
        p += 2
    replicas = 3*ceil(F(m*m*p**4,3*c*c*(n-1)**3))
    return p, replicas


def parabola_triples(p, shift):
    """All a,b,w in F_p^2 with a+b+w on the parabola translated by (0,shift)."""
    for a,b in product(range(p*p),repeat=2):
        ax,ay = divmod(a,p)
        bx,by = divmod(b,p)
        for u in range(p):
            w = ((u-ax-bx)%p)*p + ((u*u+shift-ay-by)%p)
            yield a,b,w


def critical_rows(clauses, p, replicas):
    """Glue copies on one logical variable, then stream distinct signed clone scopes."""
    clauses = tuple(tuple(row) for row in clauses)
    if not clauses or p < 3 or not prime(p) or replicas < 1:
        raise ValueError("need a source, an odd prime and at least one copy")
    for row in clauses:
        if len(row)!=3 or any(type(v) is not int or not v for v in row) or len(set(map(abs,row)))!=3:
            raise ValueError("expected proper ternary clauses")
    names = sorted({abs(v) for row in clauses for v in row})
    local = {v:i for i,v in enumerate(names)}
    shifts = Counter()
    pattern = []
    for row in clauses:
        row = sorted(row,key=abs)
        ids = tuple(local[abs(v)] for v in row)
        k = shifts[ids]
        if k == p:
            raise ValueError("the prime must accommodate all repeated scopes")
        shifts[ids] += 1
        pattern.append((ids,tuple(1 if v>0 else -1 for v in row),k))
    for r in range(replicas):
        for ids,signs,k in pattern:
            groups = tuple(0 if i==0 else r*(len(names)-1)+i for i in ids)
            for address in parabola_triples(p,k):
                yield tuple(s*(1+g*p*p+a) for s,g,a in zip(signs,groups,address))


def short_boundary_moments(n, equations, half_degree, cutoff):
    """Return signed moments and Gram components, or reject if a finite closure premise fails."""
    if cutoff<2 or half_degree<2 or n<3:
        raise ValueError("invalid moment parameters")
    edges = tuple(equations)
    if any(e<=0 or e>>n or e.bit_count()!=3 or equations[e] not in (-1,1) for e in edges):
        raise ValueError("expected distinct signed three-bit scopes")
    by_boundary = {0:1}
    for size in range(1,min(2*cutoff,len(edges))+1):
        for selected in combinations(edges,size):
            boundary = reduce(xor,selected,0)
            if boundary == 0 or (size >= cutoff and boundary.bit_count()<=2*half_degree):
                return None
            if size<cutoff and boundary.bit_count()<=2*half_degree:
                charge = 1
                for e in selected:
                    charge *= equations[e]
                if boundary in by_boundary:
                    return None
                by_boundary[boundary] = charge
    moments = {s:by_boundary.get(s,0) for s in subset_masks(n,2*half_degree)}
    basis = subset_masks(n,half_degree)
    unassigned = set(basis)
    rows = {}
    while unassigned:
        root = min(unassigned)
        block = [j for j in unassigned if moments[root^j]]
        for j in block:
            rows[j] = root,moments[root^j]
        unassigned.difference_update(block)
    return moments,rows
