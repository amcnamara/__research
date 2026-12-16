"""Rare upper errors and exact lower replies on the selected questions.

Use literal payloads and two ordinary bit functions, and a small fixed
catalogue of proofs by evaluating a gate table or following a constant
return. The miniature run is a rule test. It does not claim to fit the
full compiled universal machine into the miniature parameter budget.
"""

from collections import Counter
from itertools import product
from math import ceil
from check_adaptive_clock_proof_faces import build, extend
from check_free_bits_in_a_frozen_signed_proof import tag, untag
from check_signed_answers_on_the_same_frozen_words import fits, complete

TERNARY = (None,0,1)
MARK = b"\1\0"
LOW = b"\0\1"


def binary(n):
    return bytes(map(int,bin(n)[2:]))


def nat(v):
    assert all(x in (0,1) for x in v) and v
    return int(''.join(map(str,v)),2)


def bits(v,n):
    return bytes(v>>i & 1 for i in range(n))


def pattern(c,n):
    if not c[0]:
        return None
    p = [2*a+b for a,b in zip(c[1:2*n+1:2],c[2:2*n+1:2])]
    return None if 3 in p else tuple(TERNARY[j] for j in p)


def reply(c,n):
    p = pattern(c,n)
    return bytes(n) if p is None else bytes(complete(p))


def first_error_code(b,n):
    # Syntax of the first n bits asks for 1,0,...,0.
    return b"\1\1\0"+b"\0\1"*(n-1)+bytes(b-1-2*n)


def encode(x,b,n,j):
    raw = bytearray(2*len(x))
    raw[::2] = raw[1::2] = x
    label=binary(j).rjust(n.bit_length(),b"\0")
    return bytes(raw)+MARK+tag(binary(b))+tag(binary(n))+tag(label)


def decode(z):
    assert len(z)>2 and z[0]==z[1]
    end=next(i for i in range(0,len(z)-1,2) if z[i]!=z[i+1])
    assert z[end:end+2]==MARK
    mask=z[:end:2]
    assert mask==z[1:end:2]
    b,rest=untag(z[end+2:])
    n,rest=untag(rest)
    j,_=untag(rest)
    return mask,nat(b),nat(n),nat(j)


def G_template(z):
    return tag(b"\1\1")+tag(z)+b"\1"*(len(z)+2)


def main_payload(x,b,n,j):
    return G_template(encode(x,b,n,j))


def lower_payload(x,c):
    return tag(b"\1\0")+tag(LOW+tag(x)+tag(c))+b"\1"*(len(x)+len(c)+2)


def mask_code(x,b,columns):
    acc=0
    for j,v in enumerate(x):
        if v:
            acc^=columns[j%len(columns)]
    return bits(acc,b)


def answer(y,constant,columns):
    text,z_time=untag(y)
    z,clock=untag(z_time)
    assert text and len(clock)>0 and all(clock)
    if z[:2]==LOW:
        return 1
    assert z[0]==z[1]
    if constant:
        return 0
    x,b,n,j=decode(z)
    return reply(mask_code(x,b,columns),n)[j]


def physical(y,constant,columns):
    h=tag(bytes((1,int(constant))))+tag(binary(2))
    N=len(y)**2
    raw=h+bytes(N-len(h)-len(y))+y
    prog,rest=untag(raw)
    k,tail=untag(rest)
    assert len(raw)==N and nat(k)==2 and prog[0]==1
    payload=tail[tail.index(1):]
    assert payload==y
    return answer(payload,bool(prog[1]),columns)


def miniature():
    n,b,L = 2,8,12
    base=[1]+[1|(1<<j) for j in range(1,b)]
    masks=list(map(bytes,product(range(2),repeat=L)))
    codes=list(map(bytes,product(range(2),repeat=b)))
    first=first_error_code(b,n)
    for constant in (False,True):
        exposures=Counter()
        selected_bad=0
        upper_wrong=0
        any_proof=set()
        active=set()
        actual={}
        for x in masks:
            c=mask_code(x,b,base)
            assert c[0]==sum(x)%2
            exposures[c]+=1
            actual[x]=bytes(physical(main_payload(x,b,n,j),constant,base) for j in range(n))
            assert actual[x]==(bytes(n) if constant else reply(c,n))
            low=physical(lower_payload(x,c),constant,base)
            assert low==1
            main_truth=bytes(n)
            upper_wrong+=actual[x]!=main_truth
        assert len(exposures)==2**b and set(exposures.values())=={2**(L-b)}

        for c in codes:
            p=pattern(c,n)
            if p is None:
                continue
            # Flag 000 tries the constant return, which cites the tag only.
            # The other flags claim all but two raw inputs from a fixed
            # periodic list and propagate their values through the gates.
            if not any(c[-3:]):
                good=set(masks) if constant and not fits(p,bytes(n)) else set()
            else:
                tail=bytes(c[i%b] for i in range(2,L))
                good=set()
                for a,b0 in product((0,1),repeat=2):
                    x=bytes((a,b0))+tail
                    # Gate evaluation on the cited input. Both extra bits
                    # can be read by this miniature two-probe generator.
                    computed=bytes(n) if constant else reply(mask_code(x,b,base),n)
                    assert computed==actual[x]
                    if not fits(p,computed):
                        good.add(x)
            assert all(not fits(p,actual[x]) for x in good)
            any_proof.update(good)
            selected={x for x in good if mask_code(x,b,base)==c}
            selected_bad+=len(selected)
            active.update(selected)
            if c==first:
                if constant:
                    assert len(selected)==2**(L-b) and good==set(masks)
                else:
                    assert not good and all(actual[x]==b"\1\0" for x in masks
                                            if mask_code(x,b,base)==c)
        assert selected_bad==len(active)
        if constant:
            assert upper_wrong==0 and selected_bad>=2**(L-b)
        else:
            assert selected_bad==0 and 0<len(any_proof)<len(masks)
            assert upper_wrong*2*4**n==len(masks)*(3**n-2**n)
        print("constant",constant,"masks",len(masks),"any proof",len(any_proof),
              "lower errors",selected_bad,"upper errors",upper_wrong)


def optimality():
    counts = 0
    for n in range(1,9):
        rows = list(map(bytes,product(range(2),repeat=n)))
        must = 0
        for p in product((None,0,1),repeat=n):
            best=min(any(w) for w in rows if fits(p,w))
            assert best==any(complete(p))
            must+=best
            counts+=1
        assert must==3**n-2**n
    for n in [16,64,256]:
        assert 0<(3**n-2**n)*2**(n//3)<4**n
    print("pattern optima",counts,"through eight, rate checks through",n)


def locate():
    b,n,w=8,1,1
    code=build(b)
    L=len(code)*ceil(32768*b*(4*w+1)/len(code))
    first=first_error_code(b,n)
    target=sum(v<<i for i,v in enumerate(first))
    pivots=extend(code,range(len(code)),b)[target]
    x=bytearray(L)
    for i in pivots:
        x[i]=1
    assert mask_code(x,b,code)==first
    raw=main_payload(x,b,n,0)
    lo=lower_payload(x,first)
    assert answer(raw,False,code)==answer(lo,False,code)==1
    assert answer(raw,True,code)==0 and answer(lo,True,code)==1
    print("mask",L,"flips",pivots,"literal payload lengths",len(raw),len(lo))


if __name__ == "__main__":
    miniature()
    optimality()
    locate()
