"""Signed controls on the compressed rows and both public verification routes."""
from checking_the_printed_losses_after_matching_graphic_choices import (
    Field,Selector,calls,controls,lift,packet,probe,score)
from printing_paired_edge_slots_after_eliminating_all_links import printed
from reading_a_paired_edge_after_the_last_label_parity import acquire,read,values
from splitting_the_exterior_kernel_of_paired_slots import polar,thin


def trial(sign):
    for k in (1,0):
        n,C,P,restore=printed(k,sign)
        d,G,expand,gates,free=acquire(C)
        assert d==n==104 and not free
        assert len(thin(n,[polar(f) for f in G]))==len(G)==120
        st,W,L=read(C,fallback=False)
        assert L[0]==("kernel",104,120,25,138)
        assert L[1]==("pieces",6,[18]*3+[22]*3)
        assert L[2]==("menus",[57]*3+[89]*3,[25]*3+[40]*3,16)
        assert L[-1]==("range",1,1,0)
        tag=sign,k,n,len(C),gates,L[3],st
        if k:
            assert st=="verified" and not score(C,W)
            u=lift(P,W)
            x=restore(u)
            print(tag,"words",u,x,flush=True)
            S=Selector(W,C,sign)
            j=2*len(W)
            assert S.variables[j:j+2]==bytes((1-sign,sign))
            probe(Field(S.Q),S)
            last=S.variables[j+1]
            del S
        else:
            assert st=="empty" and W is None
            prim={abs(v):(u>>j&1)^int(v<0) for j,v in enumerate(P)}
            z=sum(prim[v]<<j for j,v in enumerate(sorted(prim)))
            bad=expand(z)
            assert lift(P,bad)==u and values(G,z) and score(C,bad)
            print(tag,"lost",score(C,bad),flush=True)
    return last


if __name__=="__main__":
    controls()
    last=[trial(s) for s in (0,1)]
    calls(packet(),last)
