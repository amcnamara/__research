"""No access to a witness during layout recovery or cut generation."""
from collections import Counter
from itertools import combinations,product
from fractions import Fraction as Q

from reading_short_sums_of_common_changes_on_a_signed_formula import (
    append, layout, selected, parts, pricing, correction, sample, order,
)
from testing_a_double_hit_on_the_two_signed_public_words import (
    fixture, rename, Random, relabel, satisfied,
)


def noise(affected, B, target, t):
    """Integrate all unused random bits exactly."""
    J = sorted(set(affected)-set(B)-{target})
    for bits in product((0,1),repeat=len(J)):
        x = tuple(i for i,b in zip(J,bits,strict=True) if b)
        yield x,((1-t)/2)**len(x)*((1+t)/2)**(len(J)-len(x))


def signed(seed,target,h,c,inside,t):
    F = fixture(seed,target,False)
    N = F.m
    q = order(N).q
    k = 1
    plan = pricing(k,N,h,c,inside,t)
    assert N==8 and plan.degree_count==2
    append(F,k,plan)
    n,H = F.full()
    p,C = rename(n,H,Random(seed+6561))
    public = layout(n,C)
    assert public.k==k
    assert public.loops==tuple(abs(p[F.tags[i,i]]) for i in range(N))
    args = (n,C,h,c,inside,t)
    random_cut = sample(*args,Random(seed).getrandbits)
    x,y = map(lambda w:relabel(w,p),F.pair(target))
    assert satisfied(C,x,y)
    difference = {i for i,w in enumerate(public.loops) if ((x^y)>>(w-1))&1}
    assert len(difference) in (0,2)
    assert (x!=y)==bool(difference)
    for T,v in public.sums.items():
        for z in (x,y):
            assert ((z>>(abs(v)-1))&1)^(v<0)==sum((T>>i)&1 for i in difference)%2

    support = Counter()
    tested = Counter()
    price = Q(0)
    address_price = Q(0)
    for coeff in product(range(q),repeat=plan.degree_count):
        B = selected(N,plan,coeff)
        chunks = parts(plan,B)
        support[len(B)] += 1
        if chunks is None:
            price += Q(N,2)*bool(difference)
            address_price += Q(N,2)*bool(difference)
            continue
        j = len(set(B)&difference)
        for a in range(N):
            if a in difference:
                sign = -t**len(difference-set(B)-{a})
            else:
                sign = (-1)**j*t**(len(difference)-j)
            average = Q(0)
            for U,prob in noise(difference,B,a,t):
                cut = correction(public,B,chunks,a,U)
                assert len(cut.nonlinear)<=h
                win = cut(x)^cut(y)
                tested[len(cut.nonlinear)] += 1
                price += prob*win
                average += prob*win
            assert average==(1-sign)/2
            address_price += (1-sign)/2
    assert price==address_price
    score = price/(N*q**2)
    # Independent symbolic evaluation on every possible changed pair.
    for Y in combinations(range(N),2):
        s = Q(0)
        for coeff in product(range(q),repeat=plan.degree_count):
            B = selected(N,plan,coeff)
            if parts(plan,B) is None:
                continue
            j = len(set(B)&set(Y))
            s += (N-2)*(-1)**j*t**(2-j)
            s -= sum(t**len(set(Y)-set(B)-{a}) for a in Y)
        if x!=y:
            assert score==(1-s/(N*q**2))/2
    print('signed',seed,target,n,len(H),'h',h,'width',plan.width,'seed sizes',
          dict(support),'controls',len(public.sums),'cuts',dict(tested),
          'first',len(random_cut.nonlinear),'hit',len(difference),score,flush=True)
    return score


if __name__=='__main__':
    above = signed(728,6,2,Q(7,8),Q(3,4),Q(1))
    split = signed(2812,12,3,Q(1,2),Q(3,4),Q(1))
    tilted = signed(2812,12,2,Q(5,8),Q(1,2),Q(1,2))
    dead = signed(413,15,2,Q(7,8),Q(3,4),Q(1))
    assert dead==0 and above==split and min(above,tilted)>Q(1,2)
    # Invalid small input, called on a bounded script.
    fallback = sample(3,[(1,-2,3)],2,Q(7,8),Q(3,4),Q(1),Random(3).getrandbits)
    assert fallback.nonlinear==()
