"""Search using the received product pairs, including degenerate factors.

An affine form is a set of unit monomials with 0 for a constant term.
Leaves of shape index the given list of pairs, regardless of any restrictions.
"""
from guard_witness_lists_on_a_tree_of_permission_cuts import (
    keep, postorder, evaluate, units, bits, basis, solver, moments)
from sampling_a_character_threshold_across_a_branching_cut import balanced


def transpose(width,rows):
    return [sum(((r>>j)&1)<<i for i,r in enumerate(rows)) for j in range(width)]


def complete(n,pairs,eqs,shape):
    # Include every missing primary direction, with zero partner.
    A=[sum(f-{0}) for f in eqs]
    x0=solver(transpose(n,A))[0](sum((0 in f)<<j for j,f in enumerate(eqs)))
    if x0 is None:
        return
    L=[sum(f-{0}) for P in pairs for f in P]
    existing=solver(A+L)[0]
    missing=[]
    for unit in units(n):
        if existing(unit) is None:
            missing.append(unit)
            existing=solver(A+L+missing)[0]
    if missing:
        side=balanced(tuple(range(len(pairs),len(pairs)+len(missing))))
        shape=(shape,side) if pairs else side
        pairs=pairs+[({u},set()) for u in missing]
        L.extend(z for u in missing for z in (u,0))
    # Remove the columns of the pin equations from the dependency checks.
    pre,K=solver(L+A)
    H=transpose(len(L),K)
    D=transpose(len(L),[pre(u) for u in units(n)])
    return x0,shape,pairs,H,D


def evaluate_pairs(n,pairs,eqs,shape,Q=(),limit=4096,log=None,*,later=False):
    """Return ('verified',[primary words]), ('empty',[]) or ('outside',[]).

    If later=True, give a simultaneous basis for every single later quadratic.
    Otherwise target the conjunction of the supplied Q, wanted zero.
    """
    pairs=list(pairs)
    eqs=list(eqs)
    if len(Q)>3:
        return 'outside',[]
    if (n<0 or limit<1 or any(len(p)!=2 for p in pairs) or
            (later and Q) or (not pairs and shape is not None)):
        raise ValueError("bad dimension, policy or input")
    if any(x<0 or x>>n or x.bit_count()>1 for f in eqs+
           [f for p in pairs for f in p] for x in f):
        raise ValueError("bad affine form")
    if any(x<0 or x>>n or x.bit_count()>2 for f in Q for x in f):
        raise ValueError("bad final quadratic")
    if pairs:
        list(postorder(shape,len(pairs)))
    pre=complete(n,pairs,eqs,shape)
    if pre is None:
        return "empty",[]
    x0,shape,P,H,D=pre

    def vector(x):
        if later:
            return moments(n,x)
        v=width=1
        for f in Q:
            a=1|(x<<1)|(int(evaluate(f,x^x0))<<(n+1))
            v=sum(v<<(j*width) for j in bits(a))
            width*=n+2
        return v

    t=len(P)
    full=(1<<(2*t))-1
    allrank=len(basis(H))
    stack=[]
    for i in list(postorder(shape,t)) if t else []:
        if i is None:
            T,B=stack.pop()
            S,A=stack.pop()
            U=S|T
        else:
            U=3<<(2*i)
        ext=[H[b] for b in bits(full^U)]
        accepts=solver(ext)[0]
        bucket={}
        def offer(k,x):
            if accepts(k) is not None:
                keep(bucket.setdefault(k,{}),vector(x),x)
        if i is None:
            for ka,X in A.items():
                for kb,Y in B.items():
                    k=ka^kb
                    if accepts(k) is None:
                        continue
                    for _,x in X.values():
                        for _,y in Y.values():
                            offer(k,x^y)
                    if len(bucket)>limit:
                        return "outside",[]
        else:
            f,g=P[i]
            for a,b in [(0,0),(0,1),(1,0)]:
                u=a^evaluate(f,x0)
                v=b^evaluate(g,x0)
                offer(H[2*i]*u^H[2*i+1]*v,D[2*i]*u^D[2*i+1]*v)
        if len(bucket)>limit:
            return "outside",[]
        if log is not None:
            rank=len(basis(ext))+len(basis(H[b] for b in bits(U)))-allrank
            assert rank>=0 and len(bucket)<=1<<rank
            log.append((U,rank,len(bucket),sum(len(B) for B in bucket.values())))
        stack.append((U,bucket))
    out=[]
    for _,v in stack[-1][1].get(0,{}).values() if t else [(1,0)]:
        x=x0^v
        if not any(evaluate(f,x) for f in Q):
            assert not any(evaluate(f,x) for f in eqs)
            assert not any(evaluate(f,x) and evaluate(g,x) for f,g in P)
            out.append(x)
    return ('verified' if out else 'empty'),out
