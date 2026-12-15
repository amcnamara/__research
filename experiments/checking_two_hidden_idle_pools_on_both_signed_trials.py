"""Verify both signs and recompute the other pin under the same primary values."""
from checking_the_printed_losses_after_matching_graphic_choices import (
    Field,Selector,calls,controls,lift,packet,probe,score,undo)
from encoding_two_idle_counts_on_a_hidden_bipartite_graph import fixture
from reading_two_capacity_tests_on_the_same_hidden_slots import select as single
from recovering_a_prescribed_red_matching_from_two_idle_pools import (
    acquire,choices,read,values)


def trial(h,sign):
    last=None
    for pin in (None,1,0):
        n,F,H,C,_,P,_=fixture(h,pin,sign)
        d,G,expand,gates,free=acquire(C)
        assert d==n and not free
        menus,y,back=choices(d,G)
        assert back and single(menus,y)[0]=="outside"
        status,W,L=read(C)
        assert L[-1]==("range",0,h,h)
        tag=h,sign,pin,n,len(C),gates,status,L
        if pin==0:
            assert status=="empty" and W is None
            public={abs(i):((u>>j)&1)^int(i<0) for j,i in enumerate(P)}
            bad=expand(sum(public[v]<<j for j,v in enumerate(sorted(public))))
            loss=score(C,bad)
            assert loss and lift(P,bad)==u and values(F,x) and values(H,u)
            print(tag,"lost",loss,flush=True)
        else:
            assert status=="verified" and not score(C,W)
            u=lift(P,W)
            x=undo(n,u)
            assert x>>(n-1)==1 and not values(F,x) and not values(H,u)
            print(tag,"words",u,x,flush=True)
            if pin is None and h==2:
                S=Selector(W,C,sign)
                j=2*len(W)
                assert S.variables[j:j+2]==bytes((1-sign,sign))
                probe(Field(S.Q),S)
                last=S.variables[j+1]
    return last


if __name__=="__main__":
    controls()
    last=[trial(2,sign) for sign in (0,1)]
    for sign in (0,1):
        trial(3,sign)
    calls(packet(),last)
