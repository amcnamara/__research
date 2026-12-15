"""Exercise the same signed source for witness search and for the count audit."""
from checking_the_printed_losses_after_matching_graphic_choices import (
    Field,Selector,calls,controls,lift,packet,probe,score,undo)
from matching_the_affine_syndromes_of_hidden_choice_blocks import (
    roots,match)
from matching_nonrooted_menus_by_their_graphic_differences import (
    select as graphic)
from reading_two_capacity_tests_on_the_same_hidden_slots import (
    acquire,bits,choices,check_graph,read,select,values)
from two_families_of_odd_demands_on_the_same_slots import fixture


def trial(t,extra,sign):
    last=None
    for pin in (None,1,0):
        n,F,H,C,_,P,_=fixture(t,pin,sign,extra=extra)
        d,G,expand,gates,free=acquire(C)
        assert n==d and not free
        menus,y,back=choices(d,G)
        M=list(map(set,menus))
        assert [len(m) for m in M]==[7]*(2*t+2)
        assert roots(M) is None and graphic(M,y)[0]=="outside"
        a,v,log=select(M,y,flow=False)
        assert log[-1][0]=="minimum"
        assert log[-1][1]==(2*t+1 if pin==0 else 2*t-1)
        status,W,L=read(C,flip=True)
        assert status==a and status!="outside" and log[0][1:3]==(2*t+2,2*t-1)
        if v is not None:
            assert not values(G,back(sum(U[w] for U,w in zip(menus,v))))
        tag=(t,extra,sign,pin,n,len(C),gates,status,log[1],log[-1])
        if pin==0:
            assert status=="empty" and W is None
            _,A,B,I=L[-1]
            assert L[-1][0]=="capacity" and len(A)+len(B)+3>len(M)+len(I)
            # Each family separately can be assigned in this recovered graph.
            _,trial,D,g=L[-2]
            T=[{x^r for x in m if x^r in D} for m,r in zip(M,L[0][3])]
            X=check_graph(T,D)
            for c in (0,1):
                U=[P[c] for P in X]
                R=sorted(set.union(*U)&set(bits(g)))
                assert len(R)==2*t-1 and match(U,R)[1] is None
            public={abs(i):((u>>j)&1)^int(i<0) for j,i in enumerate(P)}
            bad=expand(sum(public[v]<<j for j,v in enumerate(sorted(public))))
            loss=score(C,bad)
            assert loss and lift(P,bad)==u and values(F,x) and values(H,u)
            print(tag,"trial",trial,"cut",len(A),len(B),len(I),"loss",loss,flush=True)
        else:
            assert status=="verified" and not score(C,W)
            u=lift(P,W)
            x=undo(n,u)
            assert x>>(n-1)==1 and not values(F,x) and not values(H,u)
            print(tag,"trial",L[-1][1],"words",u,x,flush=True)
            if pin is None and t==3 and not extra:
                S=Selector(W,C,sign)
                j=2*len(W)
                assert S.variables[j:j+2]==bytes((1-sign,sign))
                probe(Field(S.Q),S)
                last=S.variables[j+1]
    return last


if __name__=="__main__":
    controls()
    last=[trial(3,False,s) for s in (0,1)]
    for s in (0,1):
        trial(3,True,s)
    calls(packet(),last)
