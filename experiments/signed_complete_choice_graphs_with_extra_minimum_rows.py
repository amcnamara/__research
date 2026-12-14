"""A shortest row need not kill the marks. Audit both printed signs."""
from checking_the_printed_losses_after_matching_graphic_choices import (
    Field,Selector,calls,controls,lift,packet,probe,score,undo)
from dense_marked_choices_on_long_alternating_routes import complete_even
from listing_dense_vertex_rows_by_packing_public_columns import (
    basis,detect,differences,low_trace,mixed,read,recover)
from nonrooted_choices_on_faces_and_cubic_graphs import printed
from reading_short_rows_on_a_connected_two_mark_graph import acquire,values


def compare(m,s):
    M=complete_even(m)
    for y in (2,3):
        n,F,H,(C,mark,P)=printed(M,y,s)
        status,W,log=read(C)
        assert status==("verified" if y==2 else "empty")
        if y==2:
            u=lift(P,W)
            x=undo(n,u)
            assert not score(C,W) and not values(H,u) and not values(F,x)
            old=C,W
            loss=0
        else:
            d,G,expand,_,free=acquire(C)
            assert d==n and not free and values(H,u) and values(F,x)
            key={abs(a):((u>>i)&1)^int(a<0) for i,a in enumerate(P)}
            v=sum(key[a]<<i for i,a in enumerate(sorted(key)))
            bad=expand(v)
            loss=score(C,bad)
            assert lift(P,bad)==u and loss and values(G,v)
        print("signed",m,s,y,status,n,len(C),x,u,loss,log,flush=True)
    if m==6:
        C,W=old
        sel=Selector(W,C,s)
        j=2*len(W)
        assert sel.variables[j:j+2]==bytes((1-s,s))
        probe(Field(sel.Q),sel)
        return sel.variables[j+1]


if __name__=="__main__":
    controls()
    last=[]
    for m in (6,8,10,12):
        M=complete_even(m)
        for y in range(4):
            status,_,log=recover(M,y)
            assert status==("verified" if y<3 else "empty")
            print(m,y,status,log,flush=True)
        X,P=mixed(differences(M),37)
        W=low_trace(X,require_stars=False)
        N=m*(m-1)//2
        assert len(W)==N+8 and len(basis(W))==N+1
        U,_,nodes=detect(X)
        print("tied",m,len(X),len(W),len(basis(W)),nodes,len(basis(U+P)))
        if m in (6,8):
            for s in (0,1):
                z=compare(m,s)
                if z is not None:
                    last.append(z)
    calls(packet(),last)
