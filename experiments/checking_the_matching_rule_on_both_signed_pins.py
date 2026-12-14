"""Only the independent checks receive the names used before printing."""
from choosing_a_parity_branch_on_mixed_pigeonhole_guards import (
    Field,Selector,acquire,calls,controls,fixture,packet,probe)
from matching_the_affine_syndromes_of_hidden_choice_blocks import (
    read,solve,values)


def signed(k,b,sign,copies=1,physical=False):
    n,F,H,rows,mark,P,L=fixture(k,b,sign,copies)
    status,w,log=read(rows)
    assert (status=="empty")==bool(b)
    if status=="empty":
        tag,D,N=log[-1]
        assert tag=="Hall" and len(D)==k+1 and len(N)==k
        print("Hall",k,b,sign,copies,len(rows),len(D),len(N),flush=True)
        return
    assert status=="verified"
    d,J,expand,gates,free=acquire(rows)
    assert n==d and not free
    hit,v,trace=solve(d,J)
    assert hit==status and trace==log and w==expand(v)
    assert set(w)=={abs(x) for c in rows for x in c}
    assert all(any(w[abs(a)]==int(a>0) for a in c) for c in rows)
    y=sum((w[abs(a)]^int(a<0))<<i for i,a in enumerate(P))
    original=sum(((((q>>1)&y).bit_count()^q)&1)<<i for i,q in enumerate(L))
    assert not values(H,y) and not values(F,original)
    assert original>>(n-1)==0
    print("word",k,b,sign,copies,len(rows),len(w),gates,v,original,
          log[-1],mark,w[mark],flush=True)
    if physical:
        selector=Selector(w,rows,sign)
        offset=2*len(w)
        assert selector.variables[offset:offset+2]==bytes((1-sign,sign))
        probe(Field(selector.Q),selector)
        return selector.variables[offset+1]


if __name__=="__main__":
    controls()
    forced=[]
    for k,copies in [(2,1),(3,1),(4,1),(5,1),(3,2)]:
        for b in (None,0,1):
            for sign in (0,1):
                show=k==5 and b!=1
                out=signed(k,b,sign,copies,show)
                if show and b is None:
                    forced.append(out)
    calls(packet(),forced)
