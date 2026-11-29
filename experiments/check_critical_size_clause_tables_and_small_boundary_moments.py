"""Exact finite controls for sampling discrepancy, density tuning and the local Gram construction."""

from fractions import Fraction as F
from itertools import combinations,product
from math import comb

from critical_size_clause_tables_and_small_boundary_moments import (
    critical_parameters, critical_rows, parabola_triples, short_boundary_moments,
)
from one_hidden_sign_class_on_simple_ternary_parities import cubic_population
from signed_population_classes_on_robust_row_inputs import loss


def corner_control():
    p=3
    n=p*p
    addresses = set(parabola_triples(p,0))
    assert len(addresses)==p**5
    shifts = [set(parabola_triples(p,k)) for k in range(p)]
    assert len(set.union(*shifts))==p**6 and sum(map(len,shifts))==p**6
    # Optimize the third indicator exactly for every choice of the other two.
    extreme = 0
    for a_bits in range(1<<n):
        selected = [a for a in range(n) if a_bits >> a & 1]
        single = [[sum(n*((a,b,w) in addresses)-p for a in selected) for w in range(n)] for b in range(n)]
        acc = [0]*n
        last = 0
        for j in range(1,1<<n):
            mask = j ^ (j>>1)
            bit = (last^mask).bit_length()-1
            inc = 1 if mask >> bit & 1 else -1
            acc = [v+inc*x for v,x in zip(acc,single[bit])]
            assert sum(acc)==0
            extreme = max(extreme,sum(max(0,v) for v in acc))
            last = mask
    bound = F(extreme,p*n**3)
    assert bound*bound<=F(1,p)
    return (1<<n)**3,bound


def lifted_rows_control():
    old = [(1,-2,3),(-1,2,-3),(2,3,-4),(4,3,-1)]
    p, copies = 3,3
    lifted = list(critical_rows(old,p,copies))
    n = (copies*3+1)*p*p
    assert len(lifted)==copies*len(old)*p**5==len({tuple(sorted(map(abs,row))) for row in lifted})
    assert {abs(v) for row in lifted for v in row}==set(range(1,n+1))
    neighbor = {i:set() for i in range(1,n+1)}
    for row in lifted:
        for a,b in combinations(map(abs,row),2):
            neighbor[a].add(b)
            neighbor[b].add(a)
    seen = set()
    todo = [1]
    while todo:
        i = todo.pop()
        if i not in seen:
            seen.add(i)
            todo.extend(neighbor[i]-seen)
    assert len(seen)==n
    for bits in product((0,1),repeat=4):
        base = dict(enumerate(bits,1))
        lifted_word = {}
        for v in range(1,n+1):
            g = (v-1)//(p*p)
            lifted_word[v] = bits[0 if g==0 else (g-1)%3+1]
        assert loss(lifted,lifted_word)==copies*p**5*loss(old,base)
    minus = {v for v in seen if (v-1)//(p*p)>6}
    observed = F(sum((-1)**sum(abs(v) in minus for v in row) for row in lifted),len(lifted))
    assert observed>=F(1,3) and observed-cubic_population(n,len(minus))>F(1,4)
    c=F(7,11)
    big_p,R = critical_parameters(old,c)
    variables,clauses = (R*3+1)*big_p**2,R*4*big_p**5
    assert R%3==0 and (c-F(1,10**12))**2 < F(clauses**2,variables**3) < c*c
    return len(lifted), n, observed-cubic_population(n,len(minus))


def bounded_gram_controls():
    # Disjoint proper triples make high-order boundary growth literal in these controls.
    n=12
    edges = [7 << (3*i) for i in range(4)]
    entries = 0
    for y in product((-1,1),repeat=4):
        mu,rows = short_boundary_moments(n,dict(zip(edges,y)),2,3)
        for a,(ac,sa) in rows.items():
            for b,(bc,sb) in rows.items():
                assert mu[a^b]==(sa*sb if ac==bc else 0)
                entries += 1
        assert all(mu[e]==bit for e,bit in zip(edges,y))
        assert F(sum(mu[e]**2 for e in range(1<<n) if e.bit_count()==3),comb(n,3))==F(4,220)
    # A four-check Pasch has empty boundary, and a double overlap exposes just two names.
    for scopes,cut in (([(0,1,2),(0,3,4),(5,1,4),(5,3,2)],3), ([(0,1,2),(0,1,3)],2)):
        bad = {sum(1<<i for i in e):1 for e in scopes}
        assert short_boundary_moments(6,bad,2,cut) is None
    return entries


if __name__=="__main__":
    print("literal hard lift rows, sites, and cubic discrepancy",lifted_rows_control())
    print("signed local Gram entries",bounded_gram_controls())
    print("all indicator triples via exact final-coordinate optimization",corner_control())
