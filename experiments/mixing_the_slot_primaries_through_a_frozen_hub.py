"""Input and row changes for the existing neutral-slot signed writer."""
from functools import reduce
from operator import xor
from random import Random

from two_families_of_odd_demands_on_the_same_slots import offered,rows
from testing_public_signed_triples_without_a_complete_border import encode
from checking_every_gate_on_the_exclusive_choice_pin import inverse
from twin_vacancies_on_the_actual_signed_slot_names import prod,units


def layout(s):
    h = (s-2)//2
    assert s==2*h+2 and h>=1
    w = s+4
    n = w*(s+5)+1
    first = [[(7+j)*w+i for i in range(h+1)] for j in range(h)]
    second = [[(7+h+j)*w+h+1+i for i in range(h+1)] for j in range(h)]
    free = first+second
    frozen = sorted(set(range(n))-set().union(*map(set,free))-{0})
    return n,w,free,frozen


def suffix_chart(s):
    """One dense old parity, sparse forward guards in suffix coordinates."""
    n,w,free,_ = layout(s)
    Y = [(2<<i)^2 for i in range(n)]
    Y[0] = 2
    Y[2] = (2<<2)^(2<<(n-1))
    # X_i = Y_i+Y_(i+1) on this initial part of each free slot.
    for j,row in enumerate(free[:len(free)//2]):
        for i,u in enumerate(row):
            if i!=j:
                Y[0] ^= Y[u]^Y[u+1]
    forms = [Y[i]^(Y[i+1] if (i+1)%w else 0) for i in range(n-1)]+[Y[-1]]
    h = (s-2)//2
    assert min(u.bit_count() for u in inverse(forms)) >= h*h-w
    return forms


def chart(s,kind='hub'):
    if kind=='suffix':
        return suffix_chart(s)
    n,w,free,frozen = layout(s)
    F = sum(2<<i for i in frozen)
    B = F ^ ((2<<frozen[0]) if len(frozen)%2 else 0)
    # Even rank-one update squared is the identity on the frozen block.
    forms = [2<<i for i in range(n)]
    for i in frozen:
        forms[i] ^= B
    for row in free:
        for j in row:
            forms[j] ^= F
            if kind=='hub':
                forms[j] ^= 2
    if kind=='hub':
        # The first spare-choice coordinate in slot zero is frozen to zero.
        # Its physical representative carries a parity across the first bank.
        for j,row in enumerate(free[:len(free)//2]):
            for i,x in enumerate(row):
                if i!=j:
                    forms[0] ^= forms[x]
    elif kind=='cross':
        assert len(free)>=4
        forms[free[0][0]] ^= forms[free[1][1]]
    else:
        assert kind=='plain'
    inverse(forms)
    return forms


def change(F,L):
    images = [frozenset([0]*int(v&1)+[1<<i for i in units(v>>1)]) for v in L]
    one = frozenset({0})
    def row(f):
        out = set()
        for term in f:
            out.symmetric_difference_update(reduce(prod,(images[i] for i in units(term)),one))
        return out
    return [row(f) for f in F]


def fixture(t=3,pin=0,sign=0,seed=37,extra=False,s=4,neutral=True,*,kind='hub'):
    assert t==3 and neutral
    M,y,c = offered(t,extra,s,True)
    n,F = rows(M+[[0,c]],y)
    if pin is not None:
        F.append({1<<(n-1),*([0] if pin else [])})
    L = chart(s,kind)
    H = change(F,L)
    # Sum one guard in each of seven disjoint slots. Keep the exceptional
    # long guard out of this donor in the suffix chart.
    p = 3 if kind=='suffix' else 0
    donor = reduce(xor,(H[(s+3)*i+p] for i in range(7)))
    H[p] = donor
    for i in range(len(H)):
        if sum(a.bit_count()==2 for a in H[i])<4:
            H[i] ^= donor
    R = Random(seed)
    for _ in range(30):
        i,j = R.sample(range(len(H)),2)
        v = H[i]^H[j]
        if sum(a.bit_count()==2 for a in v)>=4:
            H[i] = v
    C,mark,keys = encode(n,H,sign,14,preserve=True,with_primary=True)
    return n,F,H,C,mark,keys,L
