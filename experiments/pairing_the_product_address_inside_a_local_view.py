"""A product of two rows of majorities with a one-row linear phase.

The test uses exact integers for paired box moments and the public
table budget. --print adds a full reduced signed endpoint check.
"""
from fractions import Fraction as Fr
from random import Random
from sys import argv
from unittest.mock import patch

import numpy as np

from paying_for_one_direction_of_a_planted_clause_test import (
    admissible, bit, folded, project, signed_pair, signs, table, tap)
from cancelling_the_product_pins_on_a_signed_address_cube import multiply


WIDTH, ROWS, MASKS = 2, 64, 8
POINTS = ROWS**2
BOX = POINTS**2
MASK_COLUMNS = (1 << 16, 1 << 19, 1 << 20)


def maj(x):
    return int((x & 7).bit_count()>=2)


def code(x):
    return maj(x)+2*maj(x>>3)


def make(x,y):
    # Proper, uniquely extending gates. Bits 0..11 are pins, 12..15
    # are the four individual majorities. Four products and one XOR.
    word,rows = x+(y << 6),[]
    for i in range(12):
        a = 1<<i
        b,c = 1<<((i+1)%12),1<<((i+2)%12)
        rows.extend((a|b|c, (a & ~word)|v) for v in table([b,c]))
    for j in range(4):
        c = 1<<(12+j)
        word |= c*maj(word>>(3*j))
        for pair in (3,5,6):
            a = pair<<(3*j)
            rows += [(a|c,a),(a|c,c)]
    for i,j,k in ((12,14,16),(12,15,17),(13,14,18),(17,18,19),(13,15,20)):
        a,b,c = 1<<i, 1<<j, 1<<k

        def gate(u):
            f,g = bool(u&a),bool(u&b)
            return f ^ g if k==19 else f and g
        word |= c*gate(word)
        rows.extend((a|b|c,v) for v in table([a,b,c]) if gate(v) != bool(c&v))
    assert all(d.bit_count()==3 and word & d != bad for d,bad in rows)
    assert project(MASK_COLUMNS,word)==multiply(code(x),code(y))
    return word,rows


def matrix(f):
    return np.array([[f(x,y) for y in range(ROWS)]
                     for x in range(ROWS)],dtype=np.int64)


def cube(f):
    # Unnormalized sum over the four corners.
    a = f@f.T
    return int((a*a).sum())


def phase(u,x,y):
    high = multiply(code(x),code(y))
    # The mixed term requires both rows. Its coefficients can be
    # nonlinear on x but the dependence on y is linear.
    correction = multiply(code(x),(y&1)+2*((y>>3)&1))
    return signs(u & (high ^ correction))


def tests():
    best = max(abs(sum(signs((m&x)^maj(x)) for x in range(8))) for m in range(8))
    assert best == 4
    costs = []
    for u in range(MASKS):
        vals = []
        for a in range(4):
            selected = sum(bit(u & (a<<i)) for i in range(WIDTH))
            vals.append(Fr(1,4)**selected)
        costs.append(sum(vals)/4)
    # Ordered pairs, including equal ones. Every bound is attained.
    terms = [matrix(lambda x,y: phase(u,x,y)) for u in range(MASKS)]
    for i,f in enumerate(terms):
        for j,g in enumerate(terms):
            assert Fr(cube(f*g),BOX) == costs[i ^ j]
    K = sum(costs)/MASKS
    assert K == Fr(139,256)
    print("paired costs",list(map(str,costs)),"mean",K)

    # Dropping the high coefficient makes T*T vanish modulo T^2.
    short = sum(costs[:4])/4
    assert short == Fr(154,256) > K
    # A public singleton S, with a matching joint phase frozen
    # before U. Charging Pr(S)^2 instead of Pr(S) would fail.
    paid,wrong = K/MASKS,K/(MASKS**2)
    observed = Fr(cube(terms[3]*terms[3]),MASKS*BOX)**2
    assert wrong < observed <= paid
    print("truncated",short,"singleton",observed,"bad price",wrong,"price",paid)
    return terms,K,costs


def checked(terms,K,costs):
    x0,y0 = 53,13
    old,F = make(x0,y0)
    rng = Random(1780)
    layout = [[rng.getrandbits(22) for _ in range(5)] for _ in range(5)]
    for j,row in enumerate(folded(layout)):
        layout[j][0] ^= bit(row&(2*old+1)) ^ int(j==0)
    # Freeze every other contribution, including all nonproduct wires.
    base = folded(layout)[0]
    words = matrix(lambda x,y: make(x,y)[0])
    nuisance = matrix(lambda x,y: signs(base & (2*int(words[x,y])+1)))
    # Two possible old joint records. The request depends on u, and
    # the local signs and allowed linear phase may depend on the reply.
    record = [matrix(lambda x,y: bit((x+1)*(y+7))),
              matrix(lambda x,y: int(x>y))]
    request = [bit(u & 5) for u in range(MASKS)]
    local = [[matrix(lambda x,y: signs((x & (u+v+1)) ^ maj(y ^ (u+v))))
              for v in range(2)] for u in range(MASKS)]

    totals = matrix(lambda x,y: 0)
    active = []
    for u,delta in enumerate(table(MASK_COLUMNS)):
        adjusted = [layout[0][:-1]+[layout[0][-1] ^ (delta<<1)]]+layout[1:]
        live = matrix(lambda x,y: signs(folded(adjusted)[0] & (2*int(words[x,y])+1)))
        reply = record[request[u]]
        signal = matrix(lambda x,y: signs(u & multiply(code(x),code(y))))
        assert np.array_equal(live,signal*nuisance)
        # For reply one use the other affine phase via an extra y bit.
        values = matrix(lambda x,y: 0)
        joint = []
        for v in range(2):
            f = terms[u] * matrix(lambda x,y: signs((y & 16)*v))
            joint.append(f)
            # The predictor has no access to the payload answer.
            mask = matrix(lambda x,y: signs((u & multiply(code(x),(y&1)+2*((y>>3)&1)))
                                            ^ ((y&16)*v)))
            predicted = local[u][v] * mask
            assert np.array_equal(live*predicted,nuisance*f*local[u][v])
            values += live*predicted*(reply==v)
        active.append(joint)
        totals += values

    # Compare with an independent uniform proposal for the first bit.
    # Its signed score averages to zero on every pin setting.
    weight = np.sign(totals)*nuisance
    signed = int(totals.sum())
    absolute = int(np.abs(totals).sum())
    print("scores actual, synthetic, absolute",Fr(signed,MASKS*POINTS),0,
          Fr(absolute,MASKS*POINTS))

    total = Fr()
    checks = 0
    for s in range(2):
        chosen = [u for u in range(MASKS) if request[u]==s]
        for v in range(2):
            domain = (record[s]==v).astype(np.int64)
            t = Fr(cube(domain),BOX)
            size = Fr(len(chosen),MASKS)
            # Hölder at each terminal, then the two challenge copies.
            m = Fr()
            for u in chosen:
                factor = weight*domain*active[u][v]
                obs = Fr(int((factor*local[u][v]).sum()),POINTS)
                b = Fr(cube(factor),BOX)
                assert obs**4 <= b
                m += b/MASKS
                for h in chosen:
                    assert Fr(cube(active[u][v]*active[h][v]),BOX)<=costs[u^h]
                    checks += 1
            assert m**2 <= t*size*K
            total += m
    assert total**2 <= 4*K
    assert Fr(absolute,MASKS*POINTS)**4 <= 8*total
    print("restricted pair checks",checks,"sum before roots",total)
    assert project(folded(layout),2*old+1)==1
    print("fixed settings, old names, clauses, measured root",x0,y0,21,len(F),1)
    if "--print" in argv:
        with patch.object(tap,"generator",admissible):
            signed_pair(F,21,old,layout,1)


if __name__ == "__main__":
    checked(*tests())
