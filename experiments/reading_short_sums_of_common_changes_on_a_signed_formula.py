"""Public parity with a bounded table using common prefix positions.

All names in the layout are one-based. Lookup of controls takes only
numbered clauses. The generator is separate and gets no satisfying bit.
Costs in this experiment are for an explicit formula, including copies.
"""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import product
from math import ceil
from typing import NamedTuple

from adding_a_local_correction_to_a_public_parity import Cut
from one_activation_body_for_all_hashes_and_parity_masks import Alphabet
from short_changes_on_all_signed_rows_of_the_public_walk import incidence
from using_one_visible_change_to_correct_the_diagonal import guards


class Plan(NamedTuple):
    width: int              # maximum fan-in, counting original changes
    chunks: int             # table budget minus one
    degree_count: int       # number of random field letters
    keep: int               # numerator over alphabet size
    tilt: Q                 # t, dyadic in (0,1]


def order(N):
    return Alphabet((N-1).bit_length())


def pricing(k,N,h,c,inside,t):
    """Fixed constants. The harmonic number rounds the natural logarithm."""
    assert h>=2 and 0<inside<(h-1)*c and 0<t<=1 and t<2*inside
    assert t.denominator & (t.denominator-1)==0
    scale = N*sum(Q(1,j) for j in range(1,k+1))/(2*k)
    cost = 16*(2+(1/t).numerator.bit_length())
    L = min(2*k,ceil(Q(cost*k,k.bit_length())))
    q = order(N).q
    return Plan(max(1,int(c*scale)),h-1,L,min(q,int(inside*scale*q/N)),t)


def selected(N,plan,coeff):
    assert len(coeff)==plan.degree_count
    f = order(N)
    def symbol(i):
        a = 0
        for z in coeff:
            a = f.mul(a,i)^z
        return a
    return tuple(i for i in range(N) if symbol(i)<plan.keep)


def parts(plan,B):
    if len(B)>plan.width*plan.chunks:
        return None
    return tuple(B[i:i+plan.width] for i in range(0,len(B),plan.width))


def append(F,k,plan):
    """Materialize the bank, with fresh names even at repeated prefixes."""
    assert F.core==F.last
    N = F.m
    D = [F.delta[i,i] for i in range(N)]
    for i,v in enumerate(D):
        for _ in range(k+1+i):
            F.copy(v)
    for coeff in product(range(order(N).q),repeat=plan.degree_count):
        for group in parts(plan,selected(N,plan,coeff)) or ():
            cur = D[group[0]]
            for j in group[1:]:
                cur = F.add(cur,D[j])
    F.aliases(F.core,0)


def equations(H):
    masks = {}
    for row in H:
        a = sorted(row,key=abs)
        key = tuple(map(abs,a))
        x = sum((v<0)<<j for j,v in enumerate(a))
        masks[key] = masks.get(key,0) | (1<<x)
    # If forbidden assignments have fixed parity on all three names
    # recover the other parity. For two-name rows discard the padding.
    for names,p in masks.items():
        if p.bit_count()!=4:
            continue
        for S in (7,3,5,6):
            sign = sum(1<<x for x in range(8) if (x&S).bit_count()%2)
            if p in (sign,255-sign):
                yield tuple(i for j,i in enumerate(names) if S>>j&1),int(p!=sign)


class Bank(NamedTuple):
    k: int
    loops: tuple
    sums: dict


def layout(n,H):
    loops = incidence(n,H)
    D = guards(loops,H)
    linked = {abs(i):set() for i in D}
    assert len(linked)==len(loops)>=4
    todo = []
    for names,v in equations(H):
        if len(names)==3:
            todo.append((*names,v))
            continue
        for x,y in (names,names[::-1]):
            if x in linked:
                linked[x].add(y)
    ranked = sorted((len(linked[abs(x)]),t,x) for t,x in zip(loops,D,strict=True))
    k = ranked[0][0]-2
    assert k>0 and all(u==k+2+i for i,(u,_,_) in enumerate(ranked))
    ordered = tuple(t for _,t,_ in ranked)
    masks = {abs(x):(1<<i,int(x<0)) for i,(_,t,x) in enumerate(ranked)}
    while True:
        previous = len(masks)
        keep = []
        for *names,v in todo:
            missing = [x for x in names if x not in masks]
            if len(missing)>=2:
                keep.append((*names,v))
                continue
            T = 0
            for x in names:
                if x in masks:
                    T ^= masks[x][0]
                    v ^= masks[x][1]
            if missing:
                masks[missing[0]] = T,v
            else:
                assert T==v==0
        todo = keep
        if len(masks)==previous:
            break
    out = {T:(-x if v else x) for x,(T,v) in masks.items() if T}
    return Bank(k,ordered,out)


def correction(bank,B,groups,a,random_set):
    """Loop polarities cancel. Pay for each signed control separately."""
    controls = tuple(bank.sums[sum(1<<i for i in part)] for part in groups)
    mask = set(B) ^ {a} | (set(random_set) - set(B) - {a})
    linear = sum(1<<(bank.loops[i]-1) for i in mask)
    if not controls:
        return Cut(linear,(),0)
    invert = sum((c<0)<<i for i,c in enumerate(controls))
    table = sum(1<<((j<<1)|1) for j in range(1<<len(controls))
                if (invert^j).bit_count()%2)
    return Cut(linear,(bank.loops[a]-1,)+tuple(abs(c)-1 for c in controls),table)


def sample(n,H,h,c,inside,t,bits):
    """The external parameters are constants fixed before input."""
    try:
        bank = layout(n,H)
        N = len(bank.loops)
        assert N & (N-1)==0
        plan = pricing(bank.k,N,h,c,inside,t)
        field = order(N)
        coeff = tuple(bits(field.degree) for _ in range(plan.degree_count))
        B = selected(N,plan,coeff)
        groups = parts(plan,B)
        if groups is not None:
            a = bits(N.bit_length()-1)
            p = (1-t)/2
            random_set = {i for i in range(N)
                          if bits(p.denominator.bit_length()-1)<p.numerator}
            return correction(bank,B,groups,a,random_set)
    except (KeyError,ValueError,AssertionError,IndexError,ZeroDivisionError):
        pass
    return Cut(bits(n),(),0)
