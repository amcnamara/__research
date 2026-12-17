"""Reduced signed example with four protected hits and two unknown low bits.

The private assignments and the meaning of the field words are checked
on the generating side. The only handles given to read are n and H.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations,product
from random import Random

from a_free_suffix_at_every_legal_signed_address import (
    hidden, Protected, Alphabet, Schedule, data_for_forms, pair_count, rename, relabel,
    satisfied, group, B, ternary, read, project, weighted, parity, packed,
)
from testing_unequal_private_dimensions_on_two_signed_words import product_gate
from prolonging_the_public_odd_power_addresses import powers, constraints, insert
from prolonging_quadratic_tests_on_the_public_address import ones
from obtaining_a_cut_by_prolonging_the_completed_address_constraints import perfect


X = powers(3,2)
TAPS = (1,2,3,7,8)
PAYLOAD = 9
PAD = 512


def bit(w,t):
    return (w>>(abs(t)-1)&1)^(t<0)


def make_source(old=PAYLOAD,seed=504,*,first_row_delta=0,second_row_delta=0):
    """Optionally change the first two shares of the first root bit."""
    assert 0 <= first_row_delta < 32 and 0 <= second_row_delta < 32
    rng = Random(seed)
    g = 9
    start = g+B
    clauses = list(group(g))
    m = start+4+5-1
    true = old<<(start-1)
    ops = []

    def wire(kind,x,y=0):
        nonlocal m
        m += 1
        ops.append((m,kind,x,y))
        if kind=="xor":
            assert abs(x)!=abs(y)
            for a,b in product((1,-1),repeat=2):
                clauses.append((a*x,b*y,-a*b*m))
        elif kind=="and":
            clauses.extend(product_gate(m,x,y,PAD))
        elif kind=="copy":
            clauses.extend(ternary((m,-x),PAD))
            clauses.extend(ternary((-m,x),PAD))
        else:
            assert kind=="bit"
            clauses.extend(ternary((m if x else -m,),PAD))
        return m

    def total(names):
        x,*rest = names
        for y in rest:
            x = wire("xor",x,y)
        return x

    for i in range(4):
        clauses.extend(ternary(((start+i)*(1 if old>>i&1 else -1),),PAD))
    masks,ends = [],[]
    for t in TAPS:
        flag = start+4+len(masks)
        clauses.extend(ternary((-flag,g),PAD))
        rows = [rng.randrange(32) for _ in range(5)]
        if not masks:
            rows[0] ^= first_row_delta
            rows[1] ^= second_row_delta
        masks.append(rows)
        here = []
        for row in rows:
            x = wire("bit",row&1)
            for i in range(4):
                x = wire("xor",x,start+i) if row>>(i+1)&1 else wire("copy",x)
            here.append(x)
        ends.append(here)
        z = total([flag]+here)
        clauses.extend(ternary((z,-t),PAD))
        clauses.extend(ternary((-z,t),PAD))

    pairs = {(i,j):wire("and",i,j) for i,j in combinations(range(1,7),2)}
    rels = constraints(6,X)
    for row in rels:
        assert (0,0) not in row
        y = total([j if not i else pairs[i,j] for i,j in row])
        clauses.extend(ternary((-y,),PAD))
    assert m<=PAD
    for i in range(m+1,PAD+1):
        clauses.extend(ternary((-i,),PAD))
    val = 0
    for i,rows in enumerate(masks):
        for mask in rows:
            val ^= parity(((old<<1)|1)&mask)<<i
    addr = X[val&7]|(val>>3<<6)
    true |= addr
    for t,kind,x,y in ops:
        b = (x if kind=="bit" else bit(true,x) if kind=="copy" else
             bit(true,x)^bit(true,y) if kind=="xor" else bit(true,x)&bit(true,y))
        true |= b<<(t-1)
    assert all(any(bit(true,v) for v in row) for row in clauses)
    assert all([bit(true,t) for t in R]==[parity(((old<<1)|1)&u) for u in M]
               for R,M in zip(ends,masks))
    return clauses,true,val,m


def high(rows,x):
    return [sum(parity(((x<<1)|1)&v)<<i for i,v in enumerate(block)) for block in rows]


def chord(indices):
    x = 0
    for i in indices:
        x ^= 1<<i
    return x


def generator():
    rng = Random(633)
    for _ in range(300):
        H = [[rng.randrange(128) for _ in range(2)] for _ in range(4)]
        images = {chord(high(H,x)) for x in X}
        ranks = {}
        for r in sum(H,[]):
            insert(ranks,r>>1)
        if len(ranks)==6 and 0 not in images and len(images)>=5:
            assert perfect(range(1,5),images) is None
            return H
    raise ValueError


def build(H,seed=741):
    rng = Random(seed)
    rows,true,val,m = make_source()
    d = 8
    M,inverse = hidden(rng)
    R = [rng.getrandbits(d+1) for _ in range(d*5)]
    for i,v in enumerate(M):
        for j in range(5):
            v ^= R[5*i+j]>>1
        R[5*i] ^= v<<1
        R[5*i] ^= sum(a&1 for a in R[5*i:5*i+5])%2
    forms = [(1,0)]+[(0,0)]*(d+4*pair_count(d))
    for j,block in enumerate(H):
        for i,row in enumerate(block,1):
            a = sum(parity(inverse[1<<l]&(row>>1))<<l for l in range(d))
            c = row&1
            rest = [(rng.getrandbits(1),rng.getrandbits(8)) for _ in range(8)]
            for e,w in rest:
                a ^= w
                c ^= e
            f = d+1+j*pair_count(d)+9*i
            forms[f:f+9] = [(c,a)]+rest
    field = Alphabet(d)
    polys = data_for_forms(field,forms)
    for i in range(len(polys)):
        if polys[i]==[0,0]:
            polys[i] = [0]

    def random_lows():
        for j in range(4):
            f = d+1+j*pair_count(d)
            for i in range(f,f+9):
                polys[i] = [rng.randrange(256) for _ in range(4)]

    for i in list(range(8))+list(range(len(polys)-80,len(polys))):
        polys[i] = [rng.randrange(256) for _ in range(3)]
    total = 0
    while True:
        total += 1
        assert total<100
        random_lows()
        # Cheap check before emitting gates.
        x = sum(parity(r&((true<<1)|1))<<i for i,r in enumerate(R))
        a = sum(parity(x>>(j*5)&31)<<j for j in range(8))
        def low(j):
            f = d+1+j*pair_count(d)
            b = 0
            for p in polys[f:f+9]:
                w = 0
                for c in reversed(p):
                    w = field.mul(w,a)^c
                b ^= w&1
            return b
        expect = [2*v+low(i) for i,v in enumerate(high(H,true&63))]
        if len(set(expect))==4:
            break
    print("source",len(rows),m,val,total,expect,flush=True)
    F = Protected(PAD,rows,d,R,polys,field,Schedule(field.q,[field.q]*2))
    positions = lambda u: F.direct(F.raw(u),positions=True)
    assert positions(true)==expect
    v,w,r = F.direct(F.raw(true))
    assert r==4 and any(v) and any(w)
    points = []
    for x in range(64):
        fibre = [positions(x|(y<<6)) for y in range(4)]
        assert all([u>>1 for u in S]==high(H,x) for S in fibre)
        points.append([chord(S) for S in fibre])
    return F,true,points


def check():
    H = generator()
    print("high",H,X,flush=True)
    f,true,table = build(H)
    n,clauses = f.full()
    p,C = rename(n,clauses,Random(281))
    print("signed",n,len(C),flush=True)
    x,y = (relabel(v,p) for v in f.pair(true))
    assert x!=y and satisfied(C,x,y)
    P = read(n,C,power=4)
    print(P,flush=True)
    assert P.trace==[1,7,8,8] and P.calls==32 and P.dimension==2
    order = [P.loops.index(abs(p[f.tags[i,i]])) for i in range(8)]
    def visible(z):
        return sum(1<<order[i] for i in ones(z))
    dirs = P.directions
    assert len(dirs)==4 and all(project(dirs,visible(3<<(2*i)))==0 for i in range(4))
    assert P.unsafe==0 and len(P.images)>=5
    assert perfect(P.loops,P.images) is None
    assert all(len({project(dirs,visible(z)) for z in table[u]})==1 for u in X)
    actual = packed(x^y,P.loops)
    assert actual==visible(table[true&63][true>>6&3])
    assert actual.bit_count()==4
    T = (weighted(P.images)[0]-1).bit_length()
    outcomes = Counter()
    for j in range(1<<(T+8)):
        tape = iter((j,j&255))
        mask = packed(P.cut(n,lambda _:next(tape)).linear,P.loops)
        outcomes[mask] += 1
        assert all(not parity(mask&v) for v in dirs.values())
    def rate(z):
        return Fraction(sum(f for a,f in outcomes.items() if parity(z&a)),sum(outcomes.values()))
    legal = {visible(z) for u in X for z in table[u]}
    all_hits = {visible(z) for F in table for z in F}
    assert 0 not in legal and min(map(rate,legal))>Fraction(1,2)
    assert any(rate(z)==0 and z.bit_count()==4 for z in all_hits)
    print("controls",len(all_hits),len(legal),len(P.images),actual,rate(actual),
          sorted(set(map(rate,legal))),len(outcomes),sum(outcomes.values()))


if __name__=="__main__":
    check()
