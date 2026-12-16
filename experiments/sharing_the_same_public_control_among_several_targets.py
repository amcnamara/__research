"""At a transition, keep the expected bank weight just below capacity.

Register several target hits against the very same field word. A
duplicated target cancels in both the linear and the table part.
"""
from fractions import Fraction as Q
from itertools import product
from math import ceil, isqrt
from random import Random

from reading_short_sums_of_common_changes_on_a_signed_formula import (
    Plan, Cut, append, layout, selected, parts, order,
)
from testing_a_double_hit_on_the_two_signed_public_words import (
    fixture, rename, relabel, satisfied,
)


def transition(N,k,J,b):
    slots = min(2*k,ceil(Q(48*k,k.bit_length())))
    gap = isqrt(isqrt(k**3))
    cap = J*b
    q = order(N).q
    return Plan(b,J,slots,min(q,max(0,(cap-gap)*q//N)),Q(1))


def common(public,B,chunks,targets):
    flip = set()
    for a in targets:
        flip ^= {a}
    A = sorted(flip)
    bits = sum(1<<(public.loops[i]-1) for i in flip ^ set(B))
    if not A or not chunks:
        return Cut(bits,(),0)
    regs = tuple(public.sums[sum(1<<j for j in t)] for t in chunks)
    offset = sum(v<0 for v in regs)%2
    names = tuple(public.loops[i]-1 for i in A)+tuple(abs(v)-1 for v in regs)
    mask = (1<<len(A))-1
    table = sum(1<<z for z in range(1<<len(names))
                if (z&mask).bit_count()%2 and (offset+(z>>len(A)).bit_count())%2)
    return Cut(bits,names,table)


def choose(n,H,h,J,budget,bits):
    """h,J and the public width schedule are fixed for this reader."""
    try:
        public = layout(n,H)
        N = len(public.loops)
        assert N & (N-1)==0 and 0<J<h
        plan = transition(N,public.k,J,budget(N,public.k))
        assert plan.width>0
        seed = tuple(bits(order(N).degree) for _ in range(plan.degree_count))
        B = selected(N,plan,seed)
        chunks = parts(plan,B)
        if chunks is not None:
            A = tuple(bits(N.bit_length()-1) for _ in range(h-J))
            return common(public,B,chunks,A)
    except (KeyError,ValueError,AssertionError,IndexError,ZeroDivisionError):
        pass
    return Cut(bits(n),(),0)


def pilot():
    k,N,J,b = 1,8,2,2
    plan = transition(N,k,J,b)
    f = fixture(728,6,False)
    append(f,k,plan)
    n,H = f.full()
    p,C = rename(n,H,Random(16783))
    public = layout(n,C)
    assert public.k==k
    candidate = choose(n,C,4,2,lambda n,k:2,Random(2155).getrandbits)
    assert len(candidate.nonlinear)<=4
    x,y = [relabel(w,p) for w in f.pair(6)]
    assert satisfied(C,x,y)
    Z = {i for i,d in enumerate(public.loops) if ((x^y)>>(d-1))&1}
    assert len(Z)==2
    tested = paired = collisions = 0
    correct = Q(0)
    for coeff in product(range(8),repeat=2):
        B = selected(N,plan,coeff)
        chunks = parts(plan,B)
        if chunks is None:
            correct += N*N//2
            continue
        for a,c in product(range(N),repeat=2):
            cut = common(public,B,chunks,(a,c))
            ok = cut(x)^cut(y)
            assert ok==(((a in Z)^(c in Z)) or len(Z&set(B))%2)
            correct += ok
            tested += 1
            paired += len(cut.nonlinear)==4
            collisions += a==c
    # E parity on valid B, accounting for three overflow seeds.
    eta = (1-(1-Q(4,N))**2)/2
    expected = (Q(61,64)*eta + (1-eta)*Q(30,64)+Q(3,128))
    assert correct/(N**4)==expected
    print('two targets',n,len(C),tested,paired,collisions,eta,expected)


def optimise(N,k,J,b):
    """Single target below the last transition. Exact rational rounding."""
    plan = transition(N,k,J,b)
    gap = Q(1,isqrt(k.bit_length()))
    r = 2*k
    log_base = sum((Q(1,i) for i in range(r+1,N+1)),Q(0))
    q = order(N).q
    scale = 1<<k.bit_length()
    t = Q(max(1,min(scale,int(Q(2*r*plan.keep*scale,q)/(log_base+gap)))),scale)
    size = 16*(2+ceil(1/t).bit_length())
    L = min(r,ceil(Q(size*k,k.bit_length())))
    return Plan(b,J,L,plan.keep,t)


def tilted(n,H,h,budget,bits):
    """One requested target. Use the bank printed by optimise."""
    from reading_short_sums_of_common_changes_on_a_signed_formula import correction
    try:
        public = layout(n,H)
        N = len(public.loops)
        assert N & (N-1)==0 and h>=2
        plan = optimise(N,public.k,h-1,budget(N,public.k))
        assert plan.width>0
        seed = tuple(bits(order(N).degree) for _ in range(plan.degree_count))
        B = selected(N,plan,seed)
        chunks = parts(plan,B)
        if chunks is not None:
            a = bits(N.bit_length()-1)
            p = (1-plan.tilt)/2
            random_set = {i for i in range(N)
                          if bits(p.denominator.bit_length()-1)<p.numerator}
            return correction(public,B,chunks,a,random_set)
    except (KeyError,ValueError,AssertionError,IndexError,ZeroDivisionError):
        pass
    return Cut(bits(n),(),0)


def small_tilted():
    plan = optimise(8,1,2,2)
    assert 0<plan.tilt<=1
    f = fixture(728,6,False)
    append(f,1,plan)
    n,H = f.full()
    p,C = rename(n,H,Random(3189))
    run = Random(1701)
    cut = tilted(n,C,3,lambda n,k:2,run.getrandbits)
    x,y = [relabel(w,p) for w in f.pair(6)]
    assert satisfied(C,x,y)
    print('tilted',plan,n,len(C),len(cut.nonlinear),cut(x)^cut(y))
    assert len(cut.nonlinear)==3
    print('finite plan',optimise(1024,32,2,10))


if __name__=='__main__':
    pilot()
    small_tilted()
