"""Compile a simultaneous minimum-size list before any exceptional filters.

The base promise and the solver are those for hidden binary clauses.
The parameters d and k are fixed bounds, not unrestricted inputs.
"""

from itertools import combinations
from filtering_a_hidden_binary_system_by_one_more_quadratic import (
    acquire,evaluate,filtered,macaulay,saturated,units)
from surviving_public_selector_monomials import product_term


def basis(n,base,d):
    """Each result is (word,indicator). The indicator hits exactly this
    word among itself and its predecessors and may hit later words.
    """
    if d<0:
        raise ValueError("negative degree")
    base = list(map(frozenset,base))
    span = macaulay(n,saturated(n,base),max(2,d))
    chosen = []
    for r in range(min(n,d)+1):
        for subset in combinations(units(n),r):
            monomial = sum(subset)
            if monomial in span:
                continue
            g = {monomial}
            for y,p in chosen:
                if evaluate(g,y):
                    g ^= p
            z,_ = filtered(n,base,g^{0})
            if z is None:
                return None
            chosen.append((z,g))
    return chosen


def conjunction(filters):
    """Return one equation whose zeroes are the common zeroes."""
    h = {0}
    for q in filters:
        g = set()
        for m in h:
            g ^= product_term(set(q)^{0},m)
        h = g
    return h^{0}


def withhold(n,rows,k):
    """Withhold up to k individual quadratics at unspecified positions."""
    rows = tuple(map(frozenset,rows))
    for r in range(min(k,len(rows))+1):
        for excluded in combinations(range(len(rows)),r):
            base = [f for i,f in enumerate(rows) if i not in excluded]
            extra = conjunction(rows[i] for i in excluded)
            z,trace = filtered(n,base,extra)
            if z is not None and all(not evaluate(f,z) for f in rows):
                return z,excluded,trace
    return None,None,[]


def read(rows,k):
    rows = tuple(rows)
    parsed = acquire(rows)
    if parsed is None:
        return None,None,[]
    n,F,expand,_,_ = parsed
    z,omitted,trace = withhold(n,F,k)
    if z is None:
        return None,None,[]
    word = expand(z)
    assert all(any(word[abs(l)]==int(l>0) for l in c) for c in rows)
    return word,omitted,trace
