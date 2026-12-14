"""Minimize the remaining affine tests when the excess polar support is bounded.

Use the public polar families in 0121e025c. Each branch names one family.
The representative must be chosen with the quotient by affine rows in view.
The cap counts two-dimensional steps before quotienting.
"""
from acquiring_an_order_before_mixed_affine_readouts import (
    families,labels,next_row,normal,plane)
from inserting_unary_guards_between_ordered_polar_planes import (
    add,apply,basis,data,fill,insert,pack,polar,solver,units,unpack)
from keeping_an_extra_test_live_on_mixed_quadratic_rows import multiply,thin


def jump(C,A,family):
    """The cheapest two-normal extension in this family, if one exists."""
    L,g,B=family
    D=C.copy()
    if insert(D,L) is None:
        return
    Y=C.copy()
    for a in A:
        insert(Y,a)

    def choose(rows,cost):
        for b in rows:
            if normal(D,b>>1):
                return polar(multiply(g,unpack(b))),cost
    if insert(Y,L) is None:
        return choose(B,0)
    relations=solver([normal(Y,b>>1) for b in B])[1]
    return choose((apply(B,u) for u in relations),0) or choose(B,1)


def best(n,rows,max_jumps=1):
    """Return an optimal Lift, or None for excess above the cap or no order."""
    if max_jumps<0:
        raise ValueError("negative jump cap")
    F,word,cols=data(n,rows)
    S=thin(n,[polar(f) for f in F])
    if not S:
        return fill(n,F,[])
    normals=basis(sum(t^x for t in f if t&x) for f in S for x in units(n))
    d=len(normals)-len(S)
    if not 1<=d<=max_jumps:
        return
    pivots=labels(n,S)
    if pivots is None:
        return
    pool=list(families(n,F,pivots))
    affine=solver([word(polar(f)) for f in F])[1]
    A=basis(pack(add(F,u))>>1 for u in affine)
    constant=int(solver(cols)[0](word({0})) is not None)
    fixed=constant+len(A)+len(S)-len(basis(normals+A))

    def visit(C,order,left):
        while (p:=next_row(C,pool)) is not None:
            before=len(C)
            for a in plane(p):
                insert(C,a)
            assert len(C)==before+1
            order.append(p)
        if len(order)==len(S):
            assert not left
            return 0,order
        if not left:
            return
        solution=None
        for item in pool:
            step=jump(C,A,item)
            if step is None:
                continue
            p,cost=step
            if solution is not None and solution[0]<=cost:
                continue
            D=C.copy()
            for a in plane(p):
                insert(D,a)
            assert len(D)==len(C)+2
            tail=visit(D,order+[p],left-1)
            if tail is not None:
                price=cost+tail[0]
                if solution is None or price<solution[0]:
                    solution=price,tail[1]
        return solution
    answer=visit({},[],d)
    if answer is not None:
        cost,P=answer
        w=fill(n,F,P)
        assert w is not None and len(w.outputs)==fixed+cost
        return w
