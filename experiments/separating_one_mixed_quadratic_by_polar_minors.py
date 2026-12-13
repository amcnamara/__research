"""Recover a codimension-one hidden row space by Boolean Pfaffian equations."""

from itertools import combinations

from closed_public_products_below_the_last_degree import indexbits, insert


def multiply(a,b,m):
    """First m bits are linear. Store pair i<j at m+j*(j-1)/2+i."""
    result = a&b
    for j in indexbits(a|b):
        left = b if a>>j&1 else 0
        right = a if b>>j&1 else 0
        result ^= ((left^right)&((1<<j)-1)) << (m+j*(j-1)//2)
    return result


def pfaffian(n,eqs):
    """Basis of linear consequences of the four-index Pfaffians, by row span."""
    m = len(eqs)
    p = {(i,j):sum(1<<h for h,f in enumerate(eqs) if (1<<i)|(1<<j) in f)
         for i,j in combinations(range(n),2)}
    span = {}
    for i,j,k,l in combinations(range(n),4):
        value = (multiply(p[i,j],p[k,l],m) ^ multiply(p[i,k],p[j,l],m) ^
                 multiply(p[i,l],p[j,k],m))
        insert(span,value)
    return [v for j,v in span.items() if j<m]


def split(n,eqs):
    """Return the recovered base, residual and mask, or decline."""
    rows = tuple(map(frozenset,eqs))
    if any(v<0 or v.bit_length()>n or v.bit_count()>2 for f in rows for v in f):
        raise ValueError("equations must be Boolean quadratics")
    masks = pfaffian(n,rows)
    if len(masks)!=1:
        return None
    mask, = masks
    j = mask.bit_length()-1
    residual = rows[j]
    base = [f^residual if mask>>i&1 else f for i,f in enumerate(rows) if i!=j]
    return base,residual,mask
