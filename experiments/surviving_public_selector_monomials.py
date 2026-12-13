"""Compute an exact public Boolean search from partial leading rows.

Variables have zero-based indices. A square-free monomial is its support
mask. A polynomial is a set of masks with coefficient one in F2.
"""

from itertools import combinations


class Overflow(Exception):
    pass


def order(u):
    return u.bit_count(),u


def bits(mask):
    while mask:
        x = mask&-mask
        yield x
        mask ^= x


def product_term(f,u):
    out = set()
    for v in f:
        out.symmetric_difference_update((u|v,))
    return out


def forbid(ones,zeros):
    """Polynomial vanishing off the specified partial assignment."""
    if ones&zeros:
        raise ValueError("conflict")
    out = {ones}
    for x in bits(zeros):
        out |= {u|x for u in out}
    return out


def add(rows,f):
    f = set(f)
    while f:
        lead = max(f,key=order)
        if lead not in rows:
            rows[lead] = f
            return
        f ^= rows[lead]


def macaulay(n,eqs,d):
    """Lift an input relation of degree k through degree d by d-k variables."""
    rows = {}
    for f in eqs:
        if not f:
            continue
        level = max(v.bit_count() for v in f)
        if level>d:
            raise ValueError("degree")
        for k in range(d-level+1):
            for loc in combinations(range(n),k):
                add(rows,product_term(f,sum(1<<i for i in loc)))
    return rows


def avoid(n,leaders,budget):
    if 0 in leaders:
        return []
    out = [0]
    for i in range(n):
        a = 1<<i
        local = [v^a for v in leaders if v.bit_length()==i+1]
        for j in range(len(out)):
            x = out[j]
            if not any(v&x==v for v in local):
                if len(out)>=budget:
                    raise Overflow
                out.append(x|a)
    return sorted(out,key=order)


def apply(cols,v):
    y = 0
    for x in bits(v):
        y ^= cols[x.bit_length()-1]
    return y


def matrices(n,rows,base):
    """Each product of a basis monomial with one variable is computed once."""
    loc = {v:i for i,v in enumerate(base)}
    previous = {}
    cols = [[None]*len(base) for _ in range(n)]
    for u in sorted({v|(1<<i) for v in base for i in range(n)},key=order):
        if u in loc:
            y = 1<<loc[u]
        else:
            lead = min((l for l in rows if u&l==l),key=order)
            y = 0
            for term in rows[lead]-{lead}:
                w = term | (u^lead)
                assert order(w)<order(u)
                if w in loc:
                    y ^= 1<<loc[w]
                elif w in previous:
                    y ^= previous[w]
                else:
                    z = 1<<loc[0]
                    for bit in bits(w):
                        z = apply(cols[bit.bit_length()-1],z)
                    y ^= z
        previous[u] = y
        for bit in bits(u):
            v = u^bit
            if v in loc:
                cols[bit.bit_length()-1][loc[v]] = y
        if u in loc:
            for bit in bits(u):
                cols[bit.bit_length()-1][loc[u]] = y
    assert all(None not in row for row in cols)
    return cols


def commutes(cols):
    return all(apply(a,y)==apply(b,x) for a,b in combinations(cols,2)
               for x,y in zip(a,b,strict=True))


def insert(basis,x,y):
    while x:
        j = x.bit_length()-1
        if j not in basis:
            basis[j] = x,y
            return True
        row,val = basis[j]
        x ^= row
        y ^= val
    return not y


def leaves(cols,stats):
    # A normalized common left eigenvector remains through each branch.
    alive = {0:{0:(1,1)}}
    stats["widths"] = [1]
    for i,row in enumerate(cols):
        next_batch = {}
        for a,old in alive.items():
            for bit in (0,1):
                new = dict(old)
                if all(insert(new,y^(bit<<j),0) for j,y in enumerate(row)):
                    next_batch[a|(bit<<i)] = new
        alive = next_batch
        stats["widths"].append(len(alive))
        assert len(alive)<=len(row)
    return sorted(alive)


def models(n,eqs,d,budget,stats):
    if budget<1:
        raise ValueError("positive cap required")
    eqs = tuple(map(frozenset,eqs))
    rows = macaulay(n,eqs,d)
    base = avoid(n,rows,budget)
    stats.update(base=len(base),top=sum(v.bit_count()==d for v in base))
    if not base:
        return []
    cols = matrices(n,rows,base)
    stats["commute"] = commutes(cols)
    result = leaves(cols,stats)
    # A common eigenvector need not respect every input equation. A
    # selected rewrite can leave another leader with no direct check.
    stats["untested"] = result
    return [x for x in result if all(
        sum((v&x)==v for v in f)%2==0 for f in eqs)]

def clauses(n,source):
    for row in source:
        if not row or any(not 0 < abs(i) <= n for i in row):
            raise ValueError("literal")
        positives = {i-1 for i in row if i>0}
        negatives = {-i-1 for i in row if i<0}
        if not positives.intersection(negatives):
            yield forbid(sum(1<<i for i in negatives),sum(1<<i for i in positives))


def public_models(n,source,d,budget,stats):
    """Search the public CNF first, before inserting the two-promise guard.

    An overflow has its own status. The returned empty list on this branch
    only means no word was found inside the public clock.
    """
    source = tuple(map(tuple,source))
    try:
        choices = models(n,clauses(n,source),d,budget,stats)
    except Overflow:
        return "outside",[]
    for u in choices:
        assert all(any(((u>>(abs(i)-1))&1)==(i>0) for i in row) for row in source)
    return ("verified" if choices else "impossible"),choices
