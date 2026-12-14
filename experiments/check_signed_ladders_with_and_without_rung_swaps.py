"""Post-elimination replay of the two-cycle choice menus. No chart to solve."""
from itertools import product
from random import Random

from choosing_a_parity_branch_on_mixed_pigeonhole_guards import (
    Field,Selector,acquire,calls,controls,mixed,packet,probe)
from nonrooted_choices_on_faces_and_cubic_graphs import cubic,printed,rows
from pinning_maximal_classes_of_affinely_hidden_binary_clauses import decide
from recovering_an_affine_line_before_decoding_a_switched_ladder import solve
from recovering_guarded_hole_menus_after_all_parities import eliminate,values


def crossed(t,odd):
    M,y=cubic(t,odd)
    a,b=1<<(t-1),1<<(2*t-1)
    for i,x,z in ((0,a,b),(t,b,a)):
        M[i].remove(x)
        M[i].append(z)
    return M,y


def permuted(t,p,odd=False):
    M,y=cubic(t,odd)
    for i in range(t):
        M[t+i].remove(1<<(2*t+i))
        M[t+i].append(1<<(2*t+p[i]))
    return M,y


def swap(t,I):
    p=list(range(t))
    for i in I:
        j=(i+1)%t
        p[i],p[j]=p[j],p[i]
    return p


def signed():
    forced=[]
    for family,tests in ((cubic,[4,6,8]),(crossed,[6]),(paired,[10])):
        for t,odd,sign in product(tests,(0,1),(0,1)):
            M,y=family(t,odd)
            n,F,H,(clauses,*_)=printed(M,y,sign)
            m,J,lift,_,_=acquire(clauses)
            d,R,back=eliminate(m,J)
            assert d==t+1
            status,x,log=solve(d,R)
            assert status==("empty" if odd else "verified")
            if x is not None:
                w=lift(back(x))
                assert all(any(w[abs(a)]==int(a>0) for a in row) for row in clauses)
                if family is crossed:
                    sel=Selector(w,clauses,sign)
                    probe(Field(sel.Q),sel)
                    assert sel.variables[2*len(w)+1]==sign
                    forced.append(sign)
            print("signed",family.__name__,t,odd,sign,len(clauses),status,x,log,flush=True)
    assert forced==[0,1]
    return forced


def paired(t,odd):
    return permuted(t,swap(t,range(0,t-1,2)),odd)


def one(t,odd):
    return permuted(t,swap(t,[2]),odd)


def reduced(M,y,seed=37):
    n,F=rows(M,y)
    return eliminate(n,mixed(n,F,seed))[:2]


def check():
    for t,f in product((4,5,6,8,10,12,16),(cubic,crossed,one,paired)):
        for odd in range(2-t%2):
            d,G=reduced(*f(t,odd))
            st,x,log=solve(d,G)
            assert st==("empty" if odd else "verified")
            if x is not None:
                assert not values(G,x)
            if t>=10:
                assert not any(a[0]=="short" for a in log)
            if t in (5,16):
                print("mixed",t,f.__name__,odd,st,x,log,flush=True)
            if t==5 and f is crossed:
                assert decide(d,G)[0]=="outside"
    for t in (10,12):
        M,y=permuted(t,Random(t).sample(range(t),t))
        n,F=rows(M,y)
        rung=sum(1<<(2*i+1) for i in range(2*t))
        assert not values(F,rung)
        d,G=reduced(M,y)
        st,x,log=solve(d,G)
        assert st=="outside" and log[0][3:]==(1,0,0,0)
        print("other",t,log)
    for t in (5,7,9,10):
        rng=Random(35+t)
        for trial in range(25):
            if trial%3==0:
                M,_=crossed(t,0)
            else:
                I=set()
                for i in rng.sample(range(t),t):
                    if not I.intersection({(i-1)%t,(i+1)%t}) and rng.randrange(2):
                        I.add(i)
                M,_=permuted(t,swap(t,I))
            y=rng.getrandbits(3*t)
            y^=y.bit_count()%2
            d,G=reduced(M,y,243+trial)
            cnt=sum(not values(G,x) for x in range(1<<d))
            st,x,log=solve(d,G)
            assert st==("verified" if cnt else "empty")
        print("translated",t,trial+1,flush=True)


if __name__=="__main__":
    controls()
    check()
    calls(packet(),signed())
