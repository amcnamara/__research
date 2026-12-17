"""Full signed test of the calibration. Reduced s=3, L=1, j=2.

This checks the circuit, projection, coefficient correction and sampling.
The small parameters do not test asymptotic probability bounds.
"""
from collections import Counter
from fractions import Fraction
from itertools import product
from random import Random

from reading_a_free_suffix_after_the_hidden_odd_powers import (
    X, PAD, make_source, hidden, Protected, Alphabet, Schedule, data_for_forms,
    pair_count, rename, relabel, satisfied, parity, high, chord, packed, read,
    insert, perfect, generator,
)
from calibrating_the_parity_on_all_balanced_public_masks import (
    calibrated, quotient, sign, radial, certificate,
)

H = [[113,17,5],[14,25,60],[10,73,115],[4,14,114]]


def circuit(seed,*,source=make_source):
    rng = Random(seed)
    rows,true,val,m = source()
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
        for i,row in enumerate(block):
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
    for i in list(range(8))+list(range(len(polys)-80,len(polys))):
        polys[i] = [rng.randrange(256) for _ in range(3)]
    F = Protected(PAD,rows,d,R,polys,field,Schedule(field.q,[field.q]*2))
    for x,y in product(X,range(4)):
        p = F.raw(x|(y<<6))
        assert F.direct(p,positions=True)==high(H,x)
        u,v,r = F.direct(p)
        if not any(u) or not any(v) or r!=4:
            return
    return F,true


def test_case():
    raw = [chord(high(H,x)) for x in X]
    assert raw==[197,180,106,102,172,149,45,60]
    assert all(x.bit_count()==4 for x in raw)
    basis = {}
    for x in raw:
        insert(basis,x^raw[0])
    assert len(basis)==7 and perfect(range(1,9),set(raw)) is None
    M = range(256)
    assert all({parity(a&v) for v in raw}=={0,1} for a in range(1,255))
    seed = next(i for i in range(400,500) if (case:=circuit(i)) is not None)
    F,true = case
    n,C = F.full()
    perm,Q = rename(n,C,Random(847))
    print("signed",seed,n,len(Q),flush=True)
    a,b = (relabel(x,perm) for x in F.pair(true))
    assert satisfied(Q,a,b)
    # No tags, permutation, forms, groups, endpoints or solution inputs.
    P = read(n,Q,power=4)
    assert not P.unsafe and P.trace==[1,7,8,8] and P.dimension==2 and P.calls==32
    assert not P.directions and certificate(n,P,1) is None # size guard
    cells,V = quotient(P,256)
    assert quotient(P,255) is None
    corrected = calibrated(cells,V,2)
    assert corrected
    assert corrected.energy==Fraction(14176,21875)
    assert corrected.initial==Fraction(304,375)
    genuine = packed(a^b,P.loops)
    assert genuine in V
    assert set(V)=={sum(1<<P.loops.index(abs(perm[F.tags[i,i]]))
                        for i in range(8) if x>>i&1) for x in raw}
    assert all(x.bit_count()==1 for x in cells)
    B = [u for u in M if u.bit_count()==4]
    def weight(u):
        return (4-sum(sign(u,x) for x in V))**4
    before = [Fraction(sum(weight(u) for u in B if parity(v&u)),sum(map(weight,B)))
              for v in V]
    t = 1<<corrected.width
    total = corrected.cdf[-1]
    # Exact counts by disjoint intervals, including every overflow tape.
    cnt = Counter()
    left = 0
    for right in corrected.cdf:
        if right>left:
            for choice in (left,right-1):
                tape = iter((choice,))
                mask = packed(corrected.cut(lambda _:next(tape)).linear,P.loops)
                if choice==left:
                    start = mask
                assert mask==start
            cnt[mask] += 256*(right-left)
        left = right
    assert left==total and t>total>t//2
    for u in M:
        tape = iter((total,u))
        chosen = corrected.cut(lambda _:next(tape)).linear
        assert packed(chosen,P.loops)==u
        cnt[u] += t-total
    assert sum(cnt.values())==256*t
    after = {Fraction(sum(x for u,x in cnt.items() if parity(v&u)),256*t) for v in V}
    assert min(before)==Fraction(15,38) and max(before)==Fraction(141,152)
    assert after=={Fraction(10134233,16777216)}
    assert min(after)>Fraction(1,2)+Fraction(4,624*8)
    print("legal",P.trace,P.dimension,P.calls,sorted(V),genuine)
    print("law",radial(8,2),corrected.energy,corrected.initial,total,t)
    print("range",min(before),max(before),after)
    bad = [chord(high(generator(),x)) for x in X]
    assert not calibrated((1,2,4,8),bad,2)
    assert not calibrated((1,2,4,8),[1,2,3,4],1)
    print("repeated and triangular declined")


if __name__=="__main__":
    test_case()
