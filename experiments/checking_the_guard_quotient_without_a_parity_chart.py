"""Censor the affine rows before solving. Only the scorer sees the section."""
from math import factorial

from choosing_a_parity_branch_on_mixed_pigeonhole_guards import (
    Field,Selector,acquire,calls,controls,fixture,holes,mixed,packet,probe)
from matching_the_affine_syndromes_of_hidden_choice_blocks import solve as direct
from recovering_guarded_hole_menus_after_all_parities import (
    add,eliminate,plane,polar,solve,thin,values)
from recovering_locally_restricted_guard_spaces_from_public_rows import finest


def projection(k):
    n,F=holes(k)
    guards=F[:k*k]
    # Drop the free final input and impose only one parity.
    for pin in (0,1):
        force={1<<(i*(k+1)) for i in range(k)}
        if pin:
            force.add(0)
        N,R,sec=eliminate(n-1,mixed(n-1,guards+[force],100+pin))
        P=thin(N,[polar(f) for f in R])
        C=finest(N,P)
        assert len(C)==1 and len(C[0])==N
        status,x,log=solve(N,R)
        assert status=="verified" and not values(R,x)
        if k==3:
            expected=((k+2)**k+(-1)**pin*k**k)//2
            assert sum(not values(R,v) for v in range(1<<N))==expected
        print("one",k,pin,N,len(C),log[:2],flush=True)


def small():
    for k in (2,3,4):
        for pin in (None,0,1):
            n,F=holes(k,pin)
            G=mixed(n,F,37)
            m,R,section=eliminate(n,G)
            st,x,log=solve(m,R)
            P=thin(m,list(map(polar,R)))
            if k==2:
                if pin is not None:
                    assert len(P)==2 and st=="outside"
                print("boundary",pin,m,len(R),len(P),st)
                continue
            assert st==("empty" if pin==1 else "verified")
            b=finest(m,P)
            assert b is not None and len(b)==1 and len(b[0])==m
            if k==3:
                direct_count=sum(plane(add(P,z)) is not None
                                 for z in range(1,1<<len(P)))
                assert direct_count==log[0][-1]-1==k*(2*k-1)
            count=sum(not values(R,t) for t in range(1<<m))
            assert count==(0 if pin==1 else factorial(k))
            if x is not None:
                assert not values(G,section(x))
            print("small",k,pin,log[:2],count)
    projection(3)
    projection(4)


def large():
    for k,copies,pin in ((3,2,0),(3,2,1),(6,1,1)):
        n,F=holes(k,pin,copies)
        m,R,sec=eliminate(n,mixed(n,F,37))
        # A second independently chosen change of basis is invisible to
        # the reconstruction. Direct verification uses those same rows.
        G=mixed(m,R,122)
        st,x,log=solve(m,G)
        assert st==("empty" if pin else "verified")
        assert log[0][-1]==1+k*(2*(k+1)*copies-3)
        if x is not None:
            assert not values(G,x)
        print("mixed",k,copies,pin,st,log[:2],flush=True)


def printed():
    forced=[]
    for k in (3,4,5):
        for pin in (None,0,1):
            for sign in (0,1):
                n,_,_,rows,*_=fixture(k,pin,sign)
                N,H,expand,_,_=acquire(rows)
                assert N==n
                m,R,section=eliminate(N,H)
                before=direct(m,R)[0]
                st,x,log=solve(m,R)
                print("signed",k,pin,sign,len(rows),before,st,x,log[:2],flush=True)
                assert log[0][-1]==1+k*(2*k-1)
                assert log[1]==("slots",[k+1]*k,k+int(pin is not None))
                if pin==1:
                    assert st=="empty" and x is None and log[-1][0]=="Hall"
                    assert len(log[-1][1])==k+1 and len(log[-1][2])==k
                    continue
                assert before=="outside" and st=="verified"
                w=expand(section(x))
                assert all(any(w[abs(a)]==int(a>0) for a in row) for row in rows)
                if k==4 and pin==0:
                    sel=Selector(w,rows,sign)
                    probe(Field(sel.Q),sel)
                    bit=sel.variables[2*len(w)+1]
                    assert bit==sign
                    forced.append(bit)
    calls(packet(),forced)


if __name__=="__main__":
    controls()
    small()
    large()
    printed()
