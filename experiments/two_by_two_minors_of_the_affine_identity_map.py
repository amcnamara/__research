"""One lost dimension among the rejected words of a mixed binary base.

The minors here act on linear syzygies of whole Boolean equations. They do
not impose any restriction on the polar rank of a row combination.
"""

from functools import lru_cache
from itertools import combinations

from closed_public_products_below_the_last_degree import insert
from filtering_a_hidden_binary_system_by_one_more_quadratic import (
    acquire,evaluate,filtered)
from pinning_maximal_classes_of_affinely_hidden_binary_clauses import kernel
from recovering_a_binary_base_by_contracting_affine_identities import identities
from separating_one_mixed_quadratic_by_polar_minors import multiply


def candidates(n,F):
    """Return a basis for the linear tests surviving all two-minors."""
    m,syzygies = identities(n,F)
    mask = (1<<m)-1
    columns = [tuple((s>>(m*j))&mask for j in range(n+1))
               for s in syzygies]
    @lru_cache(maxsize=32768)
    def mul(a,b):
        return multiply(a,b,m) if a and b else 0
    span = {}
    linear = 0
    pairs = list(combinations(range(n+1),2))
    for a,b in combinations(columns,2):
        for i,j in pairs:
            value = mul(a[i],b[j])^mul(a[j],b[i])
            if not value:
                continue
            pivot = insert(span,value)
            if pivot is not None and pivot<m:
                linear += 1
                if linear==m:
                    return []
    return kernel(m,(f for i,f in span.items() if i<m))


def solve(n,F):
    F = tuple(map(frozenset,F))
    C = candidates(n,F)
    if len(C)!=1:
        return None,None
    b, = C
    j = b.bit_length()-1
    base = [f^F[j] if b>>i&1 else f for i,f in enumerate(F) if i!=j]
    z,_ = filtered(n,base,F[j])
    if z is not None and any(evaluate(f,z) for f in F):
        raise ArithmeticError("failed public check")
    return z,b


def read_signed(rows):
    rows = tuple(rows)
    parsed = acquire(rows)
    if parsed is None:
        return None,None
    n,F,expand,_,_ = parsed
    z,b = solve(n,F)
    if z is None:
        return None,b
    w = expand(z)
    if not all(any(w[abs(l)]==int(l>0) for l in c) for c in rows):
        raise ArithmeticError("failed original clauses")
    return w,b
