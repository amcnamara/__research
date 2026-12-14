"""Exact quadratic representatives using a binary tree on guard sites.

A leaf stores the flag and the value of the linear part of its guard.
Partial syndromes of the equations h=A x are viable in both directions.
The caller supplies the tree as nested pairs with zero-based integer leaves.
"""
from ordered_activities_from_guard_signatures import (
    accepts, bits, evaluate, keep, moments, solver, units)
from inserting_unary_guards_between_ordered_polar_planes import basis


def column_masks(rows):
    C=[0]*len(rows)
    for i,(m,b) in enumerate(rows):
        for j in bits(m):
            C[j]|=1<<i
    return C


def postorder(shape,n):
    stack=[(shape,False)]
    seen=0
    while stack:
        node,combine=stack.pop()
        if combine:
            yield None
        elif type(node) is int:
            if not 0<=node<n or (seen>>node)&1:
                raise ValueError("wrong or repeated site")
            seen|=1<<node
            yield node
        else:
            if not isinstance(node,tuple) or len(node)!=2:
                raise ValueError("binary tree required")
            a,b=node
            stack.extend(((None,True),(b,False),(a,False)))
    if seen!=(1<<n)-1:
        raise ValueError("missing site")


def factor(B):
    # A nonempty key. Pick a basis of differences from the first point.
    W=[x for _,x in B.values()]
    A={}
    for x in W[1:]:
        keep(A,x^W[0],x)
    return W,[x for _,x in A.values()]


def candidates(P,Q):
    X,U=P
    Y,V=Q
    for x in X:
        yield x|Y[0]
    for y in Y[1:]:
        yield X[0]|y
    for x in U:
        for y in V:
            yield x|y


def tree_activities(rows,tests,shape,limit=4096,log=None,*,degree=2,trace=None,
                    _tensor=None,_root=None):
    """Return raw syndrome -> words. None on key cap overflow."""
    n=len(rows)
    if limit<1 or degree not in (0,1,2):
        raise ValueError("positive cap and degree zero, one or two required")
    if any(m<0 or m>>n or b not in (0,1) for m,b in (*rows,*tests)):
        raise ValueError("invalid affine row")
    if not n and shape is None:
        return {0:[0]}
    plan=list(postorder(shape,n))
    A=column_masks(rows)
    C=[sum(((m>>i)&1)<<(n+j) for j,(m,_) in enumerate(tests))
       for i in range(n)]
    full=(1<<n)-1
    stack=[]
    for i in plan:
        if i is None:
            T,D=stack.pop()
            S,B=stack.pop()
            V=S|T
        else:
            V=1<<i
        ext=full^V
        cross=[A[j]&V for j in bits(ext)]
        inverse=solver(cross)[0]
        memo={}
        H={}

        def offer(key,words):
            # After using the exterior unit columns only key restricted
            # to V needs to be in the exterior column span.
            a=key&V
            if a not in memo:
                memo[a]=inverse(a) is not None
            if memo[a]:
                pivot=H.setdefault(key,{})
                for x in words:
                    keep(pivot,moments(n,x,degree) if _tensor is None else _tensor(x),x)

        # A supplied conjunction only needs one survivor. At the last
        # join, try every compatible pair directly without building the
        # tensor space for the entire cube.
        if _root is not None and V==full and i is None:
            target,test=_root
            live=False
            for a,P in B.items():
                Q=D.get(a^(target<<n))
                if Q is None:
                    continue
                live=True
                for _,x in P.values():
                    for _,y in Q.values():
                        if test(x|y):
                            if log is not None:
                                log.append((V,0,1,1))
                            return {target:[x|y]}
            if log is not None:
                log.append((V,0,int(live),0))
            return {}

        if i is not None:
            for x,h in ((0,0),(0,1),(1,1^rows[i][1])):
                offer((V*h)^(A[i]*x)^(C[i]*x),[V*x])
        else:
            X={k:factor(v) for k,v in B.items()}
            Y={k:factor(v) for k,v in D.items()}
            for a,P in X.items():
                for b,Q in Y.items():
                    if _tensor is None:
                        offer(a^b,candidates(P,Q))
                    else:
                        offer(a^b,(x|y for x in P[0] for y in Q[0]))
                    if len(H)>limit:
                        return None
        if len(H)>limit:
            return None
        if log is not None:
            rank=len(basis(cross))+len(basis(A[j]&ext for j in bits(V)))
            log.append((V,rank,len(H),sum(len(P) for P in H.values())))
        if trace is not None:
            trace(V,H)
        stack.append((V,H))
    assert all(not (k&full) for k in H)
    return {k>>n:[x for _,x in v.values()] for k,v in H.items()}


def tree_representatives(n,F,w,shape,limit=4096,log=None):
    """Use the same Lift as the suffix solver. Return original words."""
    if n!=len(w.flags) or n!=len(w.chart.flags):
        raise ValueError("wrong dimension")
    got=tree_activities(w.flags,w.tests,shape,limit,log)
    if got is None:
        return
    target=sum((1-b)<<i for i,(_,b) in enumerate(w.tests))
    G=w.chart.flags
    offset=sum((g&1)<<i for i,g in enumerate(G))
    C=[sum(((g>>1)&x!=0)<<i for i,g in enumerate(G)) for x in units(n)]
    inverse=solver(C)[0]
    L=[]
    for y in got.get(target,[]):
        x=inverse(y^offset)
        assert accepts(w.flags,w.tests,y)
        assert x is not None and not any(evaluate(f,x) for f in F)
        L.append(x)
    return L


def tree_filters(n,F,w,Q,shape,limit=4096,log=None):
    """Find one original word meeting up to three supplied quadratics.

    The supplied Lift w covers the base F. Return ("verified",word),
    ("empty",None) on certified failure or ("outside",None) on cap overflow.
    """
    if len(Q)>3:
        return "outside",None
    if (len(w.flags)!=n or len(w.chart.flags)!=n or
            any(m<0 or m>>n or m.bit_count()>2 for f in Q for m in f)):
        raise ValueError("bad chart or test")
    G=w.chart.flags
    offset=sum((g&1)<<i for i,g in enumerate(G))
    inverse=solver([sum(((g>>1)&x!=0)<<i for i,g in enumerate(G))
                    for x in units(n)])[0]

    def tensor(y):
        x=inverse(y^offset)
        v=width=1
        for f in Q:
            # 1, all flag bits (zero outside this piece), and the affine
            # pullback of the chosen quadratic on the zero-padded word.
            a=1|(y<<1)|(int(evaluate(f,x))<<(n+1))
            v=sum(v<<(j*width) for j in bits(a))
            width*=n+2
        return v

    def hit(y):
        x=inverse(y^offset)
        return not any(evaluate(f,x) for f in Q)
    target=sum((1-b)<<i for i,(_,b) in enumerate(w.tests))
    got=tree_activities(w.flags,w.tests,shape,limit,log,
                        _tensor=tensor,_root=(target,hit))
    if got is None:
        return "outside",None
    for y in got.get(target,[]):
        x=inverse(y^offset)
        if not any(evaluate(f,x) for f in Q):
            assert accepts(w.flags,w.tests,y)
            assert not any(evaluate(f,x) for f in F)
            return "verified",x
    return "empty",None


def suffix_tree(n):
    """The supplied order as a comb. Each non-leaf is a suffix."""
    if n<0:
        raise ValueError("nonnegative length expected")
    shape=n-1 if n else None
    for i in reversed(range(n-1)):
        shape=(i,shape)
    return shape
