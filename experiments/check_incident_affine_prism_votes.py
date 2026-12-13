"""Line sampling, incident costs, literal regular masks and tilted exponents."""

from fractions import Fraction as F
from itertools import product
from math import isqrt
from random import Random

import numpy as np

from check_a_majority_of_misleading_prism_syndrome_layers import rows_of, syndrome
from check_majority_on_uniform_reached_regular_syndromes import (
    entropy_bounds, exponent, log_bounds, sample_error,
)
from check_paired_reached_syndrome_entropy import sampled_layout
from decode_affine_prism_by_all_incident_lines import (
    AffineDecoder, cost, proved_rate, read_bit,
)
from near_uniform_protected_syndromes_by_affine_sampling import Field, parameters, symbol


class Constant:
    """The smaller received control allows all constant field words."""

    width = distance = 16

    def decode(self, row):
        return next(((i,)*16 for i in range(4) if cost(row,(i,)*16) < 16), None)


def injuries(decoder, directions, area, count):
    diff = [l for l,b in enumerate(decoder.encode_row((1,1))) if b]
    assert len(diff) == 6
    hit = []
    for j,pts in enumerate(decoder.lines()):
        if j % 16 < directions and any(t < area for t in pts):
            hit.extend(j*16+i for i in diff[:count])
    return hit


def printed():
    a = AffineDecoder(Field(4),2,2,Constant())
    assert a.width == 4096
    # Each point of the four-site subspace gets 20 below-radius wrong
    # predictions and 12 uninjured ones, counting the two slots separately.
    word = tuple(x^y for x,y in a.points)
    r = list(a.encode(word))
    changed = injuries(a,10,4,4)
    assert len(changed) == 256
    for i in changed:
        r[i] ^= 1
    assert [j for j,(b,g) in enumerate(a.incident(r,True)) if b!=word[j]] == list(range(4))
    soft = a.incident(r)
    assert all(b == v and g>0 for (b,g),v in zip(soft,word))
    assert soft[0] == (0,6*12-2*20)
    print("64 hurt lines, hard and weighted counts at zero", (20,12),(40,72))

    layout,odd,_ = sampled_layout()
    rows = rows_of(layout)
    assert layout.size == 3354616 and layout.t == 419327 and layout.k == 512
    assert sum(b << i for i,b in enumerate(a.encode((1,)*16))) == odd
    # Only the generating side sees these indices or the error word.
    chains = {p:layout.fixed+3*j*layout.k+l
              for j,tr in enumerate(layout.triples) for l,p in enumerate(tr)}
    for name,changed,depth,expected in (
            ("incident",injuries(a,9,8,4),512,320),
            ("reliability",injuries(a,16,16,4),257,1024),
            ("tie",injuries(a,16,16,6),256,1536)):
        assert len(changed) == expected
        error = np.zeros(layout.size,dtype=np.uint8)
        for d in changed:
            b = chains[d]
            error[b:b+3*depth:3] = 1
        error[2*layout.c.unpadded+3] = 1
        error[layout.finish+4] = 1
        for bit in range(2):
            error[layout.marker] = bit
            weight = int(error.sum())
            assert weight == expected*depth+2+bit <= layout.t
            rhs = syndrome(rows,error)
            full = read_bit(layout,rhs,a)
            if name == "tie":
                assert full[:2] == (0,"decline")
                print(name,bit,weight,full)
                continue
            prior = read_bit(layout,rhs,a,hard=(name=="incident"),single=(name=="reliability"))
            print(name,bit,weight,full,prior)
            assert prior[:2] == (0,"decline")
            assert full == (bit,"verified",1 if name=="incident" else 2)

def tensor_tests():
    rng = Random(1253)
    dec = AffineDecoder.printed(4,2,2,2)
    assert dec.width == 65536 and dec.outer.distance == 18
    for poly in product(range(4),repeat=2):
        row = dec.encode_row(poly)
        for flips in range(3):
            for _ in range(8):
                v = sample_error(rng,row,flips,5-2*flips)
                assert dec.line(v) == (poly,1)
        missing = tuple(None if b else 0 for b in row)
        if any(poly):
            assert dec.line(missing) == (None,0)
    cutoff = (dec.width*dec.rate).__ceil__()-1
    for ix in range(8):
        table = {(x,y) for x in range(2) for y in range(x,2) if rng.getrandbits(1)}
        w = tuple(symbol(dec.field,2,table,p) for p in dec.points)
        enc = dec.encode(w)
        flips = ix*(cutoff//2)//7
        received = sample_error(rng,enc,flips,cutoff-2*flips)
        assert cost(received,enc) == cutoff and dec.decode(received) == w
        if table:
            erased = tuple(None if b else 0 for b in enc)
            assert not list(dec.candidates(erased))
    print("field coefficient trials",16*3*8,"mixed tensor trials",8,dec.width,cutoff)


def second_moment():
    # Every subset of injured lines on the one-dimensional field, severity 2.
    for slots in range(1,5):
        points = [tuple(x for x, in Field(4).sample((u,),(v,),slots))
                  for u,v in product(range(4),repeat=2)]
        masks = [[sum(1 << i for i,row in enumerate(points) if row[j]==a)
                  for j in range(slots)] for a in range(4)]
        for bad in range(1 << 16):
            # Incidence denominator 4m. Use scaled tau = ceil(sqrt(2*rho*(m-1)/m)*4m).
            k = bad.bit_count()
            t = isqrt(k*4*slots*(slots-1))
            t += t*t < k*4*slots*(slots-1)
            excess = sum(max(0,2*sum((a & bad).bit_count() for a in row)-t)
                         for row in masks)
            assert excess <= 2*k
    print("excess checks",4*65536)


def roots():
    # Binary scalar polynomials attaining their designed distance to within
    # log Q roots by picking whole Frobenius orbits.
    for q,length in ((16,5),(64,23),(256,65),(1024,16)):
        f = Field(q)
        selected,seen = set(),set()
        p = [1]
        for z in range(q):
            if z in seen:
                continue
            orbit = set()
            while z not in orbit:
                orbit.add(z)
                z = f.mul(z,z)
            seen |= orbit
            if len(orbit)+len(p)>length:
                break
            selected |= orbit
            for y in orbit:
                p = [a ^ f.mul(y,b) for a,b in zip([0]+p,p+[0])]
        assert length-f.width <= len(selected) < length
        assert set(p) <= {0,1}
        assert selected == {x for x in range(q) if not f.eval(p,x)}
        print("field, length, binary roots",q,length,len(selected))


def rates():
    for den in (8,10,100,1000,10**6):
        d,m,q,_ = parameters(123,F(1,den))
        a = F(63,128)**d
        eta = F(m,2**d)
        tau,price = proved_rate(2*a,m,64*m)
        assert tau*tau >= 4*(m-1)*a*(1-tau)
        limiting = (1-tau)*m*a
        lo = exponent(F(1),limiting)[0]
        overlap = exponent(F(1),m*a/(1+2*(m-1)*a))[0]
        attack = exponent(F(1),m*a)[1]
        easy = exponent(F(1),eta)[1]
        arms = entropy_bounds(F(1,8))[1]-entropy_bounds(F(1,8)-eta)[0]
        assert 0 < price <= limiting < eta
        assert 0 < lo < overlap < attack < easy < arms < F(1,den)
        print("d,m,Q,tau,limiting,reader,overlap,tie,unit,arms",
              d,m,q,*map(float,(tau,limiting,lo,overlap,attack,easy,arms)))
        if den==100:
            assert lo > F('0.00025833617') and attack < F('0.00026955214')
            assert arms < F('0.00174010')
            tilted = (F(1,8)-limiting/2)/(1-limiting)
            tangent(tilted)


def tangent(q):
    # Rigorous endpoints of the Bernoulli tangent, evaluated on a physical grid.
    u,v = log_bounds(q)
    r,s = log_bounds(1-q)
    dl,dh = -1-(v+s)/2,-1-(u+r)/2
    assert 0 < dl <= dh
    for i in range(129):
        z = F(i,128)
        ent = entropy_bounds(z)[1] if 0 < i < 128 else 0
        divergence = -ent-z*v-(1-z)*s
        if i!=64:
            bound = dh+(z-F(1,2))*(s-u if i>64 else r-v)
            assert divergence >= bound
        else:
            assert divergence == dl
    print("tangent sites",129)


if __name__=="__main__":
    roots()
    rates()
    second_moment()
    tensor_tests()
    printed()
