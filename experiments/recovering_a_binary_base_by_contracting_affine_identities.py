"""Separate boundedly many mixed conditions using the coefficients of identities.

Rows are arbitrary Boolean quadratics, one bit mask per term. A missing
witness is inconclusive outside the promise in the accompanying proof.
"""

from itertools import combinations

from a_minimum_list_for_later_public_quadratic_conditions import (
    acquire, conjunction, evaluate, filtered, product_term, units)
from closed_public_products_below_the_last_degree import indexbits, insert
from semilinear_shift_grouping import solver


def identities(n,rows):
    """Kernel of the Boolean multiplication map on affine multiples."""
    if n<0:
        raise ValueError("negative dimension")
    positions = {sum(s):i for i,s in enumerate(
        s for d in range(4) for s in combinations(units(n),d))}
    def pack(f):
        return sum(1<<positions[t] for t in f)
    rows = tuple(map(frozenset,rows))
    if any(t<0 or t.bit_length()>n or t.bit_count()>2 for f in rows for t in f):
        raise ValueError("nonquadratic input")
    products = [pack(product_term(f,a)) for a in [0]+units(n) for f in rows]
    _,relations = solver(products)
    return len(rows),relations


def contracts(n,rows):
    """Coefficient span of all affine linear dependencies among the rows."""
    m,relations = identities(n,rows)
    span = {}
    mask = (1<<m)-1
    for s in relations:
        while s:
            insert(span,s&mask)
            s >>= m
    return span,len(relations)


def separate(n,rows):
    """Return rows from the supported subspace plus an output complement."""
    rows = tuple(map(frozenset,rows))
    span,count = contracts(n,rows)
    base = []
    for z in span.values():
        f = set()
        for j in indexbits(z):
            f ^= rows[j]
        if f:
            base.append(f)
    rest = [f for i,f in enumerate(rows) if i not in span]
    return base,rest,count


def attempt(n,rows,cap=1):
    """cap is a fixed bound on the number of residual equations."""
    rows = tuple(map(frozenset,rows))
    base,rest,count = separate(n,rows)
    stats = (count,len(base),len(rest))
    if len(rest)>cap:
        return None,stats,[]
    word,trace = filtered(n,base,conjunction(rest))
    if word is not None and any(evaluate(f,word) for f in rows):
        raise ArithmeticError("failed public check")
    return word,stats,trace


def read(clauses,cap=1):
    clauses = tuple(clauses)
    result = acquire(clauses)
    if result is None:
        return None,None,[]
    n,rows,expand,_,_ = result
    x,stats,trace = attempt(n,rows,cap)
    if x is None:
        return None,stats,trace
    word = expand(x)
    if not all(any(word[abs(i)]==int(i>0) for i in c) for c in clauses):
        raise ArithmeticError("failed signed check")
    return word,stats,trace
