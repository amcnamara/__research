"""A finite rational real Gram readout for the public fixed cyclic rainbow orientation."""

from fractions import Fraction as F
from itertools import combinations
from math import comb
from random import SystemRandom

from mixed_nae_rounding_at_the_original_clause_cutoff import (
    GaussianQuantiles, arctan_bounds, conditional_mixed_word, feasible_gram_vectors, rounded_word,
)
from rounding_signed_rainbow_sat_without_the_coloring import cheaper_orientation
from signed_population_classes_on_robust_row_inputs import loss
from two_point_clause_roles_on_the_received_signed_sat_prism import majority_gauge


def mixed_price_interval(terms=8):
    a,b=arctan_bounds(5,terms)
    c,d=arctan_bounds(239,terms)
    pi_low,pi_high=16*a-4*d,16*b-4*c
    terms4=[F(comb(2*j,j),4**j*(2*j+1)*4**(2*j+1)) for j in range(terms+1)]
    low=sum(terms4[:-1])
    high=low+F(16,15)*terms4[-1]
    return F(1,12)-high/(2*pi_low),F(1,12)-low/(2*pi_high)


def fixed_inequalities(rows):
    names=tuple(sorted({abs(v) for r in rows for v in r}))
    index={v:i for i,v in enumerate(names)}
    tests=set()
    for row in rows:
        like, cross=[],[]
        for a,b in combinations(row,2):
            i,j=sorted((index[abs(a)],index[abs(b)]))
            if (a<0)==(b<0):
                like.append((i,j,1))
            else:
                cross.append((i,j,-1))
        tests.update(((pair,),F(-1,2)) for pair in like)
        if cross:
            tests.add((tuple(sorted(cross)),F(-1,2)))
    return names, tuple(sorted(tests))


def fixed_phase_pass(clauses, *, deterministic=True, coins=None, record=None):
    """Return a verified word at strict source loss below 1/25; the fixed phase promise suffices."""
    clauses=tuple(tuple(r) for r in clauses)
    if not clauses or any(len(r)!=3 or 0 in r or len(set(map(abs,r)))!=3 for r in clauses):
        raise ValueError("expected proper signed ternary clauses")
    gauge=majority_gauge(clauses)
    rows=tuple(tuple(-a if gauge[abs(a)] else a for a in r) for r in clauses)
    m=len(rows)
    q=F(sum(all(a>0 for a in r) or all(a<0 for a in r) for r in rows),m)
    def tested(bits,how):
        word=cheaper_orientation(rows,bits)
        if 25*loss(rows,word)>=m:
            return None
        if record is not None:
            record["entry"]=how
        return {v:b^gauge[v] for v,b in word.items()}
    word=tested(dict.fromkeys(gauge,0),"constant")
    if word is not None:
        return word
    _,beta=mixed_price_interval()
    # The actual constant words were scored, so q/2 is at least 1/25 here.
    margin=(F(1,25)-(1-q)*beta)/2
    assert margin>0
    names,tests=fixed_inequalities(rows)
    vectors,steps=feasible_gram_vectors(names,tests,margin)
    if record is not None:
        record.update(inequalities=len(tests),gram_steps=steps,margin=margin)
    if vectors is None:
        return None
    n=len(vectors)
    for j in range(n):
        word=tested({v:int(u[j]<0) for v,u in vectors.items()},"gram-coordinate")
        if word is not None:
            return word
    for a in range(1<<(n-1).bit_length()):
        normal=[-1 if (a & j).bit_count()%2 else 1 for j in range(n)]
        word=tested(rounded_word(vectors,normal),"gram-walsh")
        if word is not None:
            return word
    grid=GaussianQuantiles(256*n/margin)
    if deterministic:
        atoms=(grid.quantile(i) for i in range(grid.mesh))
        return tested(conditional_mixed_word(vectors,rows,atoms),"conditional-gaussian")
    if coins is None:
        coins=SystemRandom()
    for _ in range(2+int(1/margin)):
        word=tested(rounded_word(vectors,[grid.draw(coins) for _ in range(n)]),"finite-gaussian")
        if word is not None:
            return word
    return None
