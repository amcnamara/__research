"""Use supplied local charts as contiguous blocks in a single guard table.

Each (U,w) supplies independent primary support normals U and a full ambient
chart w from best(n, local_rows(n,F,U), D). No new order is sought.
"""
from types import SimpleNamespace

from certifying_the_original_guard_order_before_witness_search import data, product
from inserting_unary_guards_between_ordered_polar_planes import (
    add, apply, basis, insert, pack, polar, solver, units, unpack)
from ordered_activities_from_guard_signatures import representatives


def layout(n,rows,charts):
    F,word,cols=data(n,rows)
    G=[]
    flags=[]
    tests=[]
    piv={}
    for U,w in charts:
        if w is None or len(w.flags)!=n or len(w.chart.flags)!=n:
            return
        d=len(U)
        if d<1 or d>n or any(a<=0 or a>>n for a in U):
            return
        # best completes with free ambient slots *before* the support.
        cut=n-d
        if any(g!=(0,1) for g in w.flags[:cut]):
            return
        keep=w.chart.flags[cut:]
        if any(g<0 or g>>(n+1) for g in keep):
            return
        if len(basis(list(U)+[g>>1 for g in keep]))!=d:
            return
        if any(insert(piv,g>>1) is None for g in keep):
            return
        offset=len(G)
        for source,target in [(w.flags[cut:],flags),(w.tests,tests)]:
            for mask,b in source:
                if b not in (0,1) or mask<0 or mask>>n or mask&((1<<cut)-1):
                    return
                target.append(((mask>>cut)<<offset,b))
        G.extend(keep)
    # Every independent affine row outside the support fixes a fresh bit.
    affine=[pack(add(F,r)) for r in solver([word(polar(f)) for f in F])[1]]
    for a in affine:
        if insert(piv,a>>1) is not None:
            G.append(a)
            flags.append((0,0))
    for u in units(n):
        if insert(piv,u) is not None:
            G.append(2*u)
            flags.append((0,1))
    if len(G)!=n:
        return
    names=solver([a>>1 for a in G])[0]
    known={}
    for i,g in enumerate(flags):
        if g==(0,0):
            insert(known,1<<i)
    for m,_ in tests:
        insert(known,m)
    for a in affine:
        mask=names(a>>1)
        if insert(known,mask) is not None:
            tests.append((mask,1^a^apply(G,mask)))
    # Verify the combined presentation in primary coordinates. The row
    # span check includes the affine offsets of every supplied chart.
    check=[]
    for i,(m,b) in enumerate(flags):
        if m&((2<<i)-1):
            return
        check.append(word(product(unpack(G[i]),unpack(1^b^apply(G,m)))))
    for m,b in tests:
        check.append(word(unpack(1^b^apply(G,m))))
    if not len(basis(check))==len(basis(cols))==len(basis(check+cols)):
        return
    return SimpleNamespace(flags=flags,tests=tests,chart=SimpleNamespace(flags=G))


def combine(n,F,charts,limit=4096,log=None):
    """A primary evaluation basis before one final quadratic.

    [] certifies no word. None means invalid presentation or cap overflow.
    """
    rows,word,C=data(n,F)
    if solver(C)[0](word({0})) is not None:
        return []
    w=layout(n,rows,charts)
    if w is not None:
        return representatives(n,rows,w,limit,log)
