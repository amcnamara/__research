"""Measured printed losses and both calls. Only the audit sees the input chart."""
from checking_the_printed_losses_after_matching_graphic_choices import (
    Field,Selector,calls,controls,lift,packet,probe,score,undo)
from matching_nonrooted_menus_by_their_graphic_differences import solve as prior
from nonrooted_choices_on_faces_and_cubic_graphs import printed
from recovering_a_hidden_parity_above_graphic_menu_differences import (
    acquire,read,values)


def squares(k,pin):
    M=[]
    for i in range(k):
        a,b=2<<(2*i),4<<(2*i)
        M.extend([[0,a,b,1^a^b]]*2)
    return M,pin


def compare(k,sign):
    words=[]
    for pin in (0,1):
        N,F,H,(C,mark,P)=printed(*squares(k,pin),sign)
        n,G,expand,gates,free=acquire(C)
        assert n==N and not free and prior(n,G)[0]=="outside"
        status,W,log=read(C)
        (kind,num),p=log[0]
        assert kind=="short" and num==1 and log[1]=={"squares":2*k}
        _,slots,edges,need,got=log[2]
        assert got==[need^pin]
        if pin:
            assert status=="empty" and W is None
            bits={abs(a):((u>>i)&1)^int(a<0) for i,a in enumerate(P)}
            v=sum(bits[a]<<i for i,a in enumerate(sorted(bits)))
            bad=expand(v)
            loss=score(C,bad)
            assert lift(P,bad)==u and values(G,v) and loss>0
        else:
            assert status=="verified"
            loss=score(C,W)
            u=lift(P,W)
            assert loss==0 and not values(H,u) and not values(F,undo(n,u))
            words.append((W,C,mark,u))
        print(k,sign,pin,n,len(C),gates,p,slots,edges,need,got,loss,flush=True)
    W,C,mark,u=words[0]
    print("hit",u,undo(n,u),mark,W[mark],len(W),flush=True)
    if k==4:
        sel=Selector(W,C,sign)
        j=2*len(W)
        assert sel.variables[j:j+2]==bytes((1-sign,sign))
        probe(Field(sel.Q),sel)
        return sel.variables[j+1]


if __name__=="__main__":
    controls()
    last=[]
    for k in [3,4,5,6]:
        for s in (0,1):
            x=compare(k,s)
            if x is not None:
                last.append(x)
    calls(packet(),last)
