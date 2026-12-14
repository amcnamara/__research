"""Both signs, a lost shift, the original target and the opposite demand."""
from random import Random

from choosing_a_parity_branch_on_mixed_pigeonhole_guards import (
    Field,Selector,calls,controls,mix,packet,probe)
from matching_nonrooted_menus_by_their_graphic_differences import (
    acquire,assign,choices,origin,read,realize,reduce,solver,values,xor)
from matching_the_affine_syndromes_of_hidden_choice_blocks import (
    solve as rooted)
from nonrooted_choices_on_faces_and_cubic_graphs import (
    cubic,hubs,printed,tetrahedron)


def score(C,W):
    assert set(W)=={abs(a) for row in C for a in row}
    return sum(not any(W[abs(a)]==int(a>0) for a in row) for row in C)


def lift(P,W):
    return sum((W[abs(a)]^int(a<0))<<i for i,a in enumerate(P))


def undo(n,x):
    return sum(((((v>>1)&x).bit_count()^v)&1)<<i
               for i,v in enumerate(mix(n,Random(37))))


def lost_shift(n,F,expand,C):
    M,y,back=choices(n,F)
    image,E=realize({a^b for T in M for a in T for b in T if a!=b},True)
    T=[origin(X,E) for X in M]
    base=list(map(min,M))
    goal=image(reduce(xor,base,y))
    accidental=reduce(xor,(next(u for u,a in D.items() if a==b)
                           for D,b in zip(T,base)),0)==0
    if accidental:
        # The minimum labels happen to cancel. Move the first reference point.
        base[0]=max(M[0])
        goal=image(reduce(xor,base,y))
    wrong=assign(T,goal)
    assert wrong is not None and reduce(xor,wrong)!=y
    # A tuple with the wrong syndrome has no lift through all the affine rows.
    assert back(sum(A[x] for A,x in zip(M,wrong))) is None
    # Instead impose only its local coordinates. This exposes the printed loss.
    from recovering_locally_restricted_guard_spaces_from_public_rows import (
        finest,polar,right_inverse,thin)
    S=finest(n,thin(n,[polar(f) for f in F]))
    x=right_inverse(n,[a for U in S for a in U])(
        sum(A[x] for A,x in zip(M,wrong)))
    w=expand(x)
    bad=score(C,w)
    assert bad and values(F,x)
    print("omitted offset",accidental,goal,x,bad)


def compare(tag,sign,instance,other=None,physical=False):
    n,F,G,(C,mark,P)=printed(*instance,sign)
    status,W,log=read(C,True)
    assert status=="verified" and not score(C,W)
    u=lift(P,W)
    x=undo(n,u)
    assert not values(G,u) and not values(F,x)
    d,J,expand,_,free=acquire(C)
    assert d==n and not free and rooted(n,J)[0]=="outside"
    print(tag,sign,"verified",n,len(C),len(W),x,u,log[-1],mark,W[mark],flush=True)
    if tag=="tetrahedron 0":
        lost_shift(n,J,expand,C)
    if other is not None:
        n2,D,B,(K,_,Q)=printed(*other,sign)
        assert n2==n and values(D,x) and values(B,u)
        status,W0,log=read(K,True)
        r,A,lift0,_,free0=acquire(K)
        assert status=="empty" and W0 is None and r==n and not free0
        assert rooted(n,A)[0]=="outside"
        bits={abs(a):((u>>i)&1)^int(a<0) for i,a in enumerate(Q)}
        v=sum(bits[a]<<i for i,a in enumerate(sorted(bits)))
        no=lift0(v)
        assert lift(Q,no)==u and values(A,v)
        bad=score(K,no)
        assert bad>0
        print(tag,sign,"empty",len(K),log[-1],"transported loss",bad,flush=True)
    if physical:
        sel=Selector(W,C,sign)
        i=2*len(W)
        assert sel.variables[i:i+2]==bytes((1-sign,sign))
        probe(Field(sel.Q),sel)
        return sel.variables[i+1]


if __name__=="__main__":
    controls()
    last=[]
    for s in (0,1):
        compare("tetrahedron 0",s,tetrahedron())
        compare("tetrahedron 15",s,tetrahedron(15))
        for t in (2,4,6,8):
            compare(("cubic",t),s,cubic(t),cubic(t,True))
        for t in (5,7,9):
            z=compare(("hubs",t),s,hubs(t,True),hubs(t,False),t==7)
            if z is not None:
                last.append(z)
    calls(packet(),last)
