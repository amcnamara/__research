"""Deterministic Boolean activities at small reachable cut size.

Only the supplied guard list and syndrome columns enter activities().
Each word is also a Boolean control tape. The list per syndrome preserves
every later test of degree zero, one or two, according to the requested cap.
"""

from one_guard_readouts_by_binary_group_products import accepts, bits
from inserting_unary_guards_between_ordered_polar_planes import evaluate, solver, units


def moments(n,x,degree=2):
    if degree==0:
        return 1
    y=1|(x<<1)
    if degree==2:
        for i in bits(x):
            y|=(x&((1<<i)-1))<<(n+1+n*i)
    return y


def keep(B,row,x):
    while row:
        j=row.bit_length()
        if j not in B:
            B[j]=row,x
            return True
        row^=B[j][0]
    return False


def activities(rows,tests,degree=2,limit=4096,log=None):
    """Raw linear syndrome -> list. None on live state overflow.

    The affine offsets of the tests affect only the desired dictionary key.
    The state packs guard changes below bit n and raw syndrome above it.
    """
    n=len(rows)
    if degree not in (0,1,2) or limit<1:
        raise ValueError("degree 0, 1 or 2 and a positive state cap required")
    col=[0]*n
    for j,(mask,b) in enumerate((*rows,*tests)):
        if mask<0 or mask>>n or b not in (0,1) or (j<n and mask&((2<<j)-1)):
            raise ValueError("invalid ordered chart")
        for i in bits(mask):
            col[i]|=1<<j
    states={0:{1:(1,0)}}
    for i in reversed(range(n)):
        out={}
        for state,B in states.items():
            off=state&~(1<<i)
            for a in range(1+(rows[i][1]^((state>>i)&1))):
                key=off^(a*col[i])
                D=out.setdefault(key,{})
                if len(out)>limit:
                    return None
                for _,x in B.values():
                    y=x|(a<<i)
                    keep(D,moments(n,y,degree),y)
        states=out
        if log is not None:
            log.append((len(out),sum(map(len,out.values()))))
    return {s>>n:[x for _,x in B.values()] for s,B in states.items()}


def representatives(n,F,w,limit=4096,log=None):
    """Original primary words. [] proves emptiness on a certified chart."""
    if len(w.flags)!=n or len(w.chart.flags)!=n:
        raise ValueError("wrong chart length")
    groups=activities(w.flags,w.tests,2,limit,log)
    if groups is None:
        return None
    goal=sum((1-b)<<j for j,(_,b) in enumerate(w.tests))
    G=w.chart.flags
    offset=sum((v&1)<<j for j,v in enumerate(G))
    columns=[sum(((v>>1)&x!=0)<<i for i,v in enumerate(G)) for x in units(n)]
    inverse=solver(columns)[0]
    words=[]
    for y in groups.get(goal,[]):
        x=inverse(y^offset)
        assert accepts(w.flags,w.tests,y)
        assert x is not None and not any(evaluate(f,x) for f in F)
        words.append(x)
    return words
