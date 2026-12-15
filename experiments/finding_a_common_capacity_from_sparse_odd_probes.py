"""Find too many odd tests of a mixed menu without reconstructing the graph.

There is no matching oracle or pinned label list in this module. A probe is
a set of slot-option pairs whose local truth bits have forced odd parity.
An unproved menu or an unsuccessful packing gives no negative conclusion.
"""
from collections import Counter
from functools import reduce
from itertools import combinations, product
from operator import xor

from matching_the_affine_syndromes_of_hidden_choice_blocks import choices, solver, units


def scalar(a,b):
    return (a & b).bit_count() % 2


def restrictions(menus,y):
    """A dual parity and one bit per slot, or None. No global row names."""
    base = list(map(min,menus))
    target = y ^ reduce(xor,base,0)
    cols = [(j,v,v^base[j]) for j,M in enumerate(menus) for v in M if v!=base[j]]
    n = max([target]+[u for j,v,u in cols]).bit_length()
    equations = [sum(scalar(e,u)<<a for a,(_,_,u) in enumerate(cols)) for e in units(n)]
    solve = solver(equations)[0]

    def probe(T):
        b = [int((j,v) in T) for j,v in enumerate(base)]
        p = solve(sum((int((j,v) in T)^b[j]) << a
                      for a,(j,v,_) in enumerate(cols)))
        if p is None:
            return
        c = [w^scalar(p,v) for w,v in zip(b,base)]
        return p,c,scalar(p,y)^(sum(c)%2)

    return probe


def probes(menus,y):
    """Four square vertices and a translate of the same triple per slot."""
    if not menus or any(len(M)!=7 for M in menus):
        return
    squares, spares = [],[]
    for M in menus:
        parts = [q for q in combinations(sorted(M),4) if not reduce(xor,q)]
        if len(parts)!=1:
            return
        squares.append(parts[0])
        spares.append(set(M)-set(parts[0]))
    # For a triple {x,y,z} the three codes y+z, z+x, x+y are invariant
    # under translation. They distinguish its points.
    bycode = [{x ^ reduce(xor,S):x for x in S} for S in spares]
    if any(set(U)!=set(bycode[0]) for U in bycode):
        return
    odd = restrictions(menus,y)
    fixed = [tuple((j,U[x]) for j,U in enumerate(bycode)) for x in sorted(bycode[0])]
    if any(not sign or not sign[-1] for sign in map(odd,fixed)):
        return
    sparse = []
    for j,k in combinations(range(len(menus)),2):
        for a,b in product(combinations(squares[j],2),combinations(squares[k],2)):
            T = tuple((j,x) for x in a) + tuple((k,x) for x in b)
            sign = odd(T)
            if sign and sign[-1]:
                sparse.append(T)
    return fixed,sparse


def cheap(sparse):
    """The price test can try an integral certificate first."""
    P = list(sparse)
    while P:
        freq = Counter(x for T in P for x in T)
        best = min(P,key=lambda T:(sum(freq[x] for x in T),T))
        yield best
        P = [T for T in P if set(T).isdisjoint(best)]


def repeat(sparse,m,stats,rounds=None):
    """Polynomial fallback. Increment a least overloaded set of four.

    Complete if there is a distribution on the proposed sets in which
    every point is used with probability at most 1/(m-2). Smaller limits
    affect only completeness, never the soundness of a returned list.
    """
    if not sparse or m<=3:
        return
    s = m-2
    universe = sorted({x for T in sparse for x in T})
    C = 4*(s-1)**2 + len(universe)-4
    limit = (s-1)**2*C+1
    if rounds is not None:
        limit = min(limit,rounds)
    usage = Counter()
    picked = []
    for t in range(limit):
        price = {x:max(0,s*usage[x]-t) for x in universe}
        T = min(sparse,key=lambda U:sum(price[x] for x in U))
        usage.update(T)
        picked.append(T)
        top = max(usage.values())
        stats['rounds'] = t+1
        if len(picked)>(s-1)*top:
            return top,picked[:(s-1)*top+1]


def pack(menus,y,stats,slow=True,force=False):
    a = probes(menus,y)
    if not a:
        return
    spare,sparse = a
    m = len(menus)
    picked = list(cheap(sparse))
    stats.update(slots=m,odd=len(sparse),greedy=len(picked),rounds=0)
    copies = 1
    if force or len(picked)<m-2:
        if not slow:
            return
        r = repeat(sparse,m,stats)
        if r is None:
            return
        copies,picked = r
    else:
        picked = picked[:m-2]
    selected = spare*copies+picked
    assert len(selected)==m*copies+1
    assert max(Counter(x for T in selected for x in T).values())<=copies
    stats.update(copies=copies,occurrences=sum(map(len,selected)))
    return copies,selected


def acquire_count(n,F,stats,slow=True,force=False):
    table = choices(n,F)
    if not table or table[2] is None:
        return
    menus,y,_ = table
    return pack(menus,y,stats,slow,force)
