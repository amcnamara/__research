"""Recover an ordered set of lifted polar planes before testing affine outputs.

The first calculation discards the affine part. The second restores all
permitted lifts in linear families before choosing any actual guard.
"""
from itertools import combinations

from choosing_two_affine_factors_by_their_common_difference import (
    acquire,add,apply,basis,bits,differ,insert,kernel,solver,
    terms,thin,units,unpack,values)
from separating_one_mixed_quadratic_by_polar_minors import multiply as quadratic
from closed_public_products_below_the_last_degree import normal
from inserting_unary_guards_between_ordered_polar_planes import fill,sample
from keeping_an_extra_test_live_on_mixed_quadratic_rows import multiply


def polar(f):
    return {t for t in f if t.bit_count()==2}


def plane(f):
    """Return two normal vectors of a simple nonzero polar, or None."""
    if not f:
        return
    i,j=bits(min(f))
    a=sum(t^i for t in f if t&i)
    b=sum(t^j for t in f if t&j)
    if polar(multiply(set(bits(a)),set(bits(b))))==f:
        return a,b


def polar_finder(n,S):
    """Degree-two Boolean closure on the coefficients of a polar.

    Reserve bit zero for the constant. A linear selector equation fits
    in the low m+1 bits. Only these equations can require new multiples.
    """
    m=len(S)
    pairs={(i,j):sum(1<<t for t,f in enumerate(S) if i|j in f)
           for i,j in combinations(units(n),2)}
    def minors():
        for i,j,a,b in combinations(units(n),4):
            yield (quadratic(pairs[i,j],pairs[a,b],m)^
                   quadratic(pairs[i,a],pairs[j,b],m)^
                   quadratic(pairs[i,b],pairs[j,a],m))<<1
    def extend(old,rows):
        piv=old.copy()
        todo=list(rows)
        while todo:
            j=insert(piv,todo.pop())
            if j==0:
                break
            if j is not None and j<=m:
                line=piv[j]
                for y in units(m):
                    z=quadratic(line>>1,y,m)
                    todo.append((z^(y if line&1 else 0))<<1)
        return piv
    start=extend({},minors())
    def find(mask):
        span=extend(start,[(mask<<1)^1])
        if 0 in span:
            return
        z=0
        for i in units(m):
            zero=extend(span,[i<<1])
            if 0 not in zero:
                span=zero
                continue
            span=extend(span,[(i<<1)^1])
            if 0 in span:
                return
            z|=i
        if plane(add(S,z)) is not None:
            return z
    return find


def simple(n,S):
    if all(plane(f) for f in S):
        return S
    find=polar_finder(n,S)
    B=[]
    for _ in S:
        for mask in kernel(len(S),B):
            z=find(mask)
            if z is not None:
                B.append(z)
                break
        else:
            return
    return [add(S,z) for z in B]


def labels(n,S):
    S=simple(n,S)
    if S is None:
        return
    pivots=[]
    while S:
        planes=[plane(f) for f in S]
        found=False
        for L in sorted({w for a,b in planes for w in (a,b,a^b)}):
            kill=[L]
            for a,b in planes:
                if L not in (a,b,a^b):
                    kill.extend((a,b))
            for v in kernel(n,kill):
                image=[sum(differ(f,v)) for f in S]
                if any(image):
                    f=S[image.index(L)]
                    pivots.append(L)
                    S=[g^f if e else g for g,e in zip(S,image) if g!=f]
                    found=True
                    break
            if found:
                break
        if not found:
            return
    return pivots


def families(n,F,pivots):
    """All rows g*b, where g is a pivot sign and b ranges in a subspace."""
    pos={t:i for i,t in enumerate(terms(n,2))}
    word=lambda f:sum(1<<pos[t] for t in f)
    R={}
    for f in F:
        insert(R,word(f))
    for L in sorted(set(pivots)):
        for sign in (0,1):
            g=unpack(2*L+sign)
            residual=[normal(R,word(multiply(g,unpack(x)))) for x in units(n+1)]
            W=solver(residual)[1]
            if any((b>>1) not in (0,L) for b in W):
                yield L,g,W


def next_row(C,families_,jump=False):
    """Extend C by one normal if possible, or by two on a chosen jump."""
    for L,g,W in families_:
        old=dict(C)
        fresh=insert(old,L) is not None
        if jump and not fresh:
            continue
        if fresh and not jump:
            residual=[normal(old,b>>1) for b in W]
            B=(apply(W,z) for z in solver(residual)[1])
        else:
            B=iter(W)
        for b in B:
            if (b>>1) in (0,L):
                continue
            if normal(C,b>>1) or fresh:
                return polar(multiply(g,unpack(b)))


def grow(n,S,pool,max_jumps,log):
    support=basis(t for f in S for i in units(n) if (t:=sum(differ(f,i))))
    m=len(S)
    need=len(support)-m
    log.append(("budget",m,len(support),need,len(pool)))
    if not 0<=need<=max_jumps:
        return
    def visit(C,prefix,left):
        while (f:=next_row(C,pool)) is not None:
            a,b=plane(f)
            before=len(C)
            insert(C,a)
            insert(C,b)
            assert len(C)==before+1
            prefix.append(f)
        if len(prefix)==m:
            return prefix
        if left:
            for i,item in enumerate(pool):
                f=next_row(C,[item],True)
                if f is None:
                    continue
                log.append(("jump",len(prefix),i))
                D=C.copy()
                for a in plane(f):
                    insert(D,a)
                ext=visit(D,prefix+[f],left-1)
                if ext is not None:
                    return ext
    return visit({},[],need)


def order(n,F,max_jumps=1,log=None):
    """Return the polar planes in suffix-first order. No promised chart input."""
    if log is None:
        log=[]
    S=thin(n,[polar(f) for f in F])
    if not S:
        return []
    pivots=labels(n,S)
    if pivots is not None:
        return grow(n,S,list(families(n,F,pivots)),max_jumps,log)


def solve(n,F,*,max_jumps=1,scale=1,draw=None):
    """One trial. Fixed max_jumps and scale guarantee both polynomial clocks.

    The default covers one two-normal extension and ceil(log2(n+1))
    extra affine readouts. The optional draw is for reproducible checks.
    """
    if min(n,max_jumps,scale)<0:
        raise ValueError("negative dimension or bound")
    F=tuple(map(frozenset,F))
    if any(t<0 or t>>n or t.bit_count()>2 for f in F for t in f):
        raise ValueError("quadratic primary rows expected")
    log=[]
    P=order(n,F,max_jumps,log)
    if P is None:
        return "outside",None,log
    cert=fill(n,F,P)
    if cert is None:
        return "outside",None,log
    log.append(("tests",len(cert.tests)))
    if len(cert.tests)>max_jumps+scale*n.bit_length():
        return "outside",None,log
    x=sample(n,F,cert,draw)
    if x is None:
        return "miss",None,log
    assert not values(F,x)
    return "verified",x,log


def read(rows,**options):
    rows=tuple(map(tuple,rows))
    if any(len(c)!=3 or 0 in c or len(set(map(abs,c)))!=3 for c in rows):
        return "outside",None,[]
    parsed=acquire(rows)
    if parsed is None:
        return "outside",None,[]
    n,F,expand,_,_=parsed
    status,x,log=solve(n,F,**options)
    if x is None:
        return status,None,log
    word=expand(x)
    assert set(word)=={abs(l) for c in rows for l in c}
    assert all(any(word[abs(l)]==int(l>0) for l in c) for c in rows)
    return status,word,log
