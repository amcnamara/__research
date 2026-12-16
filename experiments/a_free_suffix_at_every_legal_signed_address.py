"""The free suffix changes every physical address class. The projected
profile stays constant only on each fibre. Check all actual numbered rows.
"""
from random import Random
from fractions import Fraction as Q

from testing_the_signed_rank_one_address_without_a_chart import (
    Protected, Alphabet, Schedule, rename, relabel, satisfied, dim, pair_count,
    data_for_forms, ternary, group, B, matrix, packed,
)
from choosing_after_projection_on_the_legal_public_fibres import read, project, weighted, parity
from collections import Counter


HIGH = ((4,6),(5,13),(25,28),(23,20))


def hidden(rng):
    while True:
        order = [rng.randrange(256) for _ in range(8)]
        points = {sum(parity(x&r)<<i for i,r in enumerate(order)):x for x in range(256)}
        if len(points)==256 and min(x.bit_count() for x in order)>=2:
            return order,points


def build(target,guard,seed=31769):
    rng = Random(seed)
    d,n = 8,64
    H = list(group(11))
    for i in range(8):
        H.extend(ternary((11,(i+1)*(1 if target>>i&1 else -1)),n))
    for x,y,z in ((1,4,9),(2,3,10)):
        H.append((-x,-y,z))
        H.extend(ternary((-z,x),n))
        H.extend(ternary((-z,y),n))
    if guard:
        H.extend(ternary((-9,10),n))
        H.extend(ternary((9,-10),n))
    for i in range(11+B,n+1):
        H.extend(ternary((-i,),n))
    real = target | (((target&1)&(target>>3))<<8) | (((target>>1)&(target>>2)&1)<<9)
    assert [v for v in range(1024) if satisfied(H,v,v)]==[real]
    left,points = hidden(rng)
    R = [rng.getrandbits(n+1) for _ in range(d*5)]
    for i,key in enumerate(left):
        z=key<<1
        for j in range(5):
            z ^= R[i*5+j]
        R[i*5] ^= z
    forms = [(1,0)]+[(0,0)]*(d+4*pair_count(d))
    for t,P in enumerate(HIGH):
        for i,row in enumerate((2<<(4+t),*P)):
            a = sum(parity(points[1<<j] & (row>>1))<<j for j in range(d))
            start = d+1+pair_count(d)*t+9*i
            block = [(rng.randrange(2),rng.randrange(1<<d)) for _ in range(8)]
            c = row&1
            for v,w in block:
                a ^= w
                c ^= v
            forms[start:start+9] = [(c,a)]+block
    field = Alphabet(d)
    polys = data_for_forms(field,forms)
    polys[7].append(7)
    for i in range(8,len(polys)):
        if polys[i]==[0,0]:
            polys[i] = [0]
    # Keep all active shares. Also give the last 160 pads fresh field
    # letters so every address clears the public occurrence threshold.
    for i in range(len(polys)-160,len(polys)):
        polys[i] = [rng.randrange(256),rng.randrange(256)]
    F = Protected(n,H,d,R,polys,field,Schedule(field.q,[field.q,field.q]))
    return F,real


def pilot(target,guard=True,seed=1670):
    f,r = build(target,guard)
    n,H = f.full()
    p,C = rename(n,H,Random(seed))
    P = read(n,C)
    print('signed',target,guard,n,len(C),P,flush=True)
    x,y = [relabel(v,p) for v in f.pair(r)]
    assert x!=y and satisfied(C,x,y)
    assert packed(x^y,P.loops).bit_count()==4
    loops = tuple(abs(p[f.tags[i,i]]) for i in range(8))
    return P,x,y,loops


def verify_table(P,mask):
    def at(v,y):
        bits = (v<<1)|1
        value = 0
        for t,rows in enumerate(HIGH):
            a = y>>t&1
            a |= sum(parity(bits&c)<<(j+1) for j,c in enumerate(rows))
            value ^= 1<<P.loops.index(mask[a])
        return value
    legal = {matrix(2,x,y) for x in range(4) for y in range(4)}
    table = [[at(v,y) for y in range(16)] for v in range(16)]
    assert P.trace==[1,5,10,10] and P.calls==160 and P.dimension==4
    assert len(P.images)==5 and P.unsafe==0 and len(P.directions)==4
    assert all(any(table[v][x^y]!=table[v][x]
                   for v in legal for x in range(16)) for y in range(1,16))
    def quotient(x):
        return project(P.directions,x)
    compact = {quotient(a) for v in legal for a in table[v]}
    assert compact==P.images
    assert all(len({quotient(a) for a in table[v]})==1 for v in legal)
    assert {v for v in range(16) if 0 in map(quotient,table[v])}=={9}
    # A legal high profile can repeat across entire suffixes but no
    # nontrivial period works on the complete raw address.
    periods = [a for a in range(256) if all(
        table[v][x]==table[v^(a&15)][x^(a>>4)] for v in range(16) for x in range(16))]
    assert periods==[0]
    assert len(set().union(*(set(row) for row in table)))==80
    assert len(set().union(*(set(table[v]) for v in legal)))==60
    print("directions",len(set().union(*(set(row) for row in table))),
          len(set().union(*(set(table[v]) for v in legal))),len(compact))
    assert any(u^v in compact for u in compact for v in compact)
    terms = weighted(compact)
    T = (terms[0]-1).bit_length()
    S = Counter()
    for u in range(1<<(T+8)):
        tape = iter((u,u&255))
        cut = P.cut(max(P.loops),lambda count:next(tape))
        wire = packed(cut.linear,P.loops)
        assert all(parity(wire&c)==0 for c in P.directions.values())
        S[wire] += 1
    def score(z):
        return Q(sum(w for a,w in S.items() if parity(z&a)),sum(S.values()))
    rates = {score(x) for v in legal for x in table[v]}
    assert rates=={Q(19,32),Q(37,64)}
    assert score(table[9][12])==0
    print("draws",sum(S.values()),"distinct masks",len(S),"success",sorted(rates))
    return table,score


def check():
    good,x,y,indices = pilot(131)
    table,score = verify_table(good,indices)
    missing,z,w,indices2 = pilot(131,False)
    hostile,a,b,indices3 = pilot(201,False)
    assert indices==indices2==indices3
    assert good.loops==missing.loops==hostile.loops
    for case in (missing,hostile):
        assert case.trace==[1] and case.unsafe==1 and case.calls==256
        # The whole-word fair fallback reads exactly n fresh bits.
        seen = []
        choice = case.cut(190332,lambda n: seen.append(n) or 7)
        assert seen==[190332] and choice.linear==7
    V = [packed(c^d,good.loops) for c,d in [(x,y),(z,w),(a,b)]]
    assert V==[table[3][8],table[3][8],table[9][12]]
    print("hits",V,"stale",list(map(score,V)),"fallback",Q(1,2))


if __name__=='__main__':
    check()
