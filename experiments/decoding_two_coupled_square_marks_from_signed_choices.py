"""Two hidden bits, signed positives and one-bit changes of the demand."""
from checking_the_printed_losses_after_matching_graphic_choices import (
    Field,Selector,calls,controls,lift,packet,probe,score,undo)
from checking_two_unmarked_directions_on_long_choice_paths import paired,separate
from nonrooted_choices_on_faces_and_cubic_graphs import printed
from retaining_both_marks_on_projected_choice_menus import known
from separating_a_hidden_plane_by_the_rank_between_choice_columns import (
    acquire,choices,read,realize,values)
from itertools import combinations


def compare(k,sign):
    words=[]
    for y in (3,1):
        N,F,H,(C,mark,P)=printed(paired(k),y,sign)
        n,G,expand,gates,free=acquire(C)
        assert n==N and not free
        M,_,_=choices(n,G)
        D={a^b for X in M for a,b in combinations(X,2)}
        assert len(D)==9*k and realize(D) is None
        status,W,log=read(C,known,limit=256)
        cut,U,L=log
        _,slots,edges,detail,need,got=L[-1]
        assert detail=={"squares":2*k} and len(got)==2
        if y==1:
            assert status=="empty" and W is None and need not in got
            bits={abs(a):((u>>i)&1)^int(a<0) for i,a in enumerate(P)}
            v=sum(bits[a]<<i for i,a in enumerate(sorted(bits)))
            bad=expand(v)
            loss=score(C,bad)
            assert lift(P,bad)==u and values(G,v) and loss>0
        else:
            assert status=="verified" and need in got
            loss=score(C,W)
            u=lift(P,W)
            assert loss==0 and not values(H,u) and not values(F,undo(n,u))
            words.append((W,C,mark,u))
        print(k,sign,y,n,len(C),gates,cut,U,slots,edges,need,got,loss,flush=True)
    W,C,mark,u=words[0]
    print("hit",u,undo(n,u),mark,W[mark],len(W),flush=True)
    if k==6:
        sel=Selector(W,C,sign)
        j=2*len(W)
        assert sel.variables[j:j+2]==bytes((1-sign,sign))
        probe(Field(sel.Q),sel)
        return sel.variables[j+1]


if __name__=="__main__":
    controls()
    for k in (6,9):
        for s in (0,1):
            for y in (5,7):
                n,F,H,(C,mark,P)=printed(separate(k),y,s)
                status,W,log=read(C,known,limit=256)
                assert status==("verified" if y==5 else "empty")
                if W is not None:
                    assert not score(C,W) and not values(H,lift(P,W))
                    assert not values(F,undo(n,lift(P,W)))
                print("separate",k,s,y,len(C),status,log,flush=True)
    last=[]
    for k in [6,7,8]:
        for s in (0,1):
            x=compare(k,s)
            if x is not None:
                last.append(x)
    calls(packet(),last)
