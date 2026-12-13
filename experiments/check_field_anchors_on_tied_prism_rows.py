"""An illegal tied word, misleading untied lines and two protected signs."""

from fractions import Fraction as F
from itertools import product
from random import Random

import numpy as np

from check_a_majority_of_misleading_prism_syndrome_layers import rows_of, syndrome
from check_majority_on_uniform_reached_regular_syndromes import exponent
from decode_affine_prism_by_all_incident_lines import (
    AffineDecoder, chain_guesses, proved_rate, representative, soft_thresholds,
)
from deterministic_tensor_lists_for_affine_prism_votes import BASE, TARGET, BinaryLists
from field_anchors_for_incident_prism_lists import FieldAnchors
from majority_on_uniform_reached_regular_syndromes import Evaluation, LinearForms, cost
from near_uniform_protected_syndromes_by_affine_sampling import Field, parameters, symbol
from packets_of_translated_protected_sat_syndromes import extended_layout
from regular_three_check_amplification_of_binary_tensor_triples import ExactRegular
from three_sparse_checks_for_affine_prism_disclosure import TernaryLift


def rates():
    for den in (8,10,100,1000,10**6):
        d,m,q,_ = parameters(123,F(1,den))
        a = BASE**d
        eta = F(m,2**d)
        delta = F(31,32)*2*TARGET*BASE**(d-2)
        assert delta == F(31,32)*F(12,7)*a/BASE
        prev = proved_rate(2*a,m,64*m)[0]
        tau,finite = proved_rate(delta,m,64*m)
        lim = (1-tau)*m*delta/2
        lower = exponent(F(1),lim)[0]
        upper = exponent(F(1),eta)[1]
        previous = exponent(F(1),(1-prev)*m*a)[1]
        assert previous < lower
        assert (lower > upper) == (den != 10**6)
        if den==100:
            assert lower > F("0.00043052963") > F("0.0004") > F("0.00036944037") > upper
            assert finite > eta
        print("order, cost, prior, list and paired exponents",d,
              *map(float,(lim,previous,lower,upper)))


def projected():
    # Here use *all* first evaluation points and functionals. The finite
    # field size permits a direct independent list and tensor comparison.
    a = AffineDecoder.printed(4,2,2,2)
    forms = [a.field.form(x,h,2) for x,h in product(range(4),repeat=2)]
    dec = FieldAnchors(a,BinaryLists(Evaluation(4,a.field.modulus,2),1),forms,2,3)
    rng = Random(107)
    tests = 0
    for tag in range(8):
        terms = [p for i,p in enumerate(((0,0),(0,1),(1,1))) if tag>>i&1]
        w = tuple(symbol(a.field,2,set(terms),point) for point in a.points)
        for z,u in product(range(4),repeat=2):
            assert dec.supports(z,w[z::4],u,w[u::4])
            assert dec.evaluate(w[z::4],u)==dec.evaluate(w[u::4],z)
        for _ in range(12):
            r = list(w)
            bad = rng.randrange(4)
            for z in range(4):
                if z==bad:
                    r[z::4] = [rng.randrange(4) for _ in range(16)]
                else:
                    for j,i in enumerate(rng.sample(range(16),9)):
                        pos = 4*i+z
                        r[pos] = None if j<5 else w[pos]^rng.randrange(1,4)
            # Each of the three retained field columns pays at most 13.
            assert w in dec.proposals(tuple(r))
            tests += 1
    print("unshortened two-mode, one arbitrary field argument",tests,dict(dec.log))


class SmallTable:
    """One Hadamard direction x and one full field argument z."""

    width = 16
    distance = 6

    def __init__(self):
        self.words = {(u,v):tuple(((x&u).bit_count()%2) ^ (z if (x&v).bit_count()%2 else 0)
                        for x,z in product(range(4),repeat=2)) for u,v in product(range(4),repeat=2)}

    def decode(self,r):
        return next((w for w in self.words.values() if cost(r,w)<self.distance), None)


def layout(word):
    pos = [i for i,b in enumerate(word) if b]
    checks = [1<<j for j,b in enumerate(word) if not b]
    checks.extend((1<<i)|(1<<j) for i,j in zip(pos,pos[1:]))
    core = TernaryLift(len(word),checks,1<<pos[0],0)
    base = ExactRegular(core,Field(4).triples(len(word)))
    return extended_layout(base,512,F(sum(word),len(word)))


def pinned(row,words):
    # Exact elimination on the one-dimensional homogeneous space.
    return [w for w in words if all(b is None or b==c for b,c in zip(row,w,strict=True))]


def support_comparison(dec,table,obs,mixed):
    a = dec.affine
    guesses = a.incident(obs)
    assert {g for _,g in guesses}=={0,120}
    row = next(soft_thresholds(guesses))
    zero = table.words[0,0]
    target = table.words[1,2]
    assert row.count(None)==6 and cost(row,target)==(8 if mixed else 6)
    assert pinned(row,[zero,target])==([] if mixed else [target])
    assert not list(a.candidates(obs))
    choices,_ = dec.lists(row)
    assert list(map(len,choices))==[1,4,4,4]
    proposals = set(dec.proposals(row))
    assert proposals=={table.words[1,0],target}
    binary = [sum(((v&h).bit_count()%2) != (fill if b is None else (b&h).bit_count()%2)
                  for h in range(4) for v,b in zip(target,row)) for fill in (0,1)]
    assert binary==([12,16] if mixed else [10,14])
    print("mixed, pinned, expanded costs, field proposals",mixed,int(not mixed),binary,len(proposals))


def physical():
    t = SmallTable()
    a = AffineDecoder(Field(4),2,2,t)
    dec = FieldAnchors(a,BinaryLists(LinearForms(4),1),list(range(4)),2,3)
    legal = a.encode(t.words[1,2])
    erased = a.encode(t.words[0,2])
    assert sum(legal)==1440 and sum(erased)==1056
    m = layout(legal)
    M = rows_of(m)
    assert m.size==3144952 and m.t==393119
    lift = lambda u: np.frombuffer(m.lift(sum(b<<i for i,b in enumerate(u))),dtype=np.uint8)
    odd = lift(legal)
    assert not any(syndrome(M,odd)) and odd[m.marker] and odd.sum()>2*m.t
    assert any(syndrome(M,lift(erased)))
    assert any(syndrome(M,lift(a.encode(t.words[1,0]))))
    extra = a.encode(tuple(int(i==7) for i in range(16)))
    wrong = [0]*a.width
    for i,points in enumerate(a.lines()):
        if 7 in points and not any(t.words[0,2][p] for p in points):
            wrong[16*i:16*i+16] = extra[16*i:16*i+16]
    assert sum(wrong)==132 and not any(x and y for x,y in zip(wrong,erased))
    for mixed in (False,True):
        model = tuple(None if e else v^(w*int(mixed)) for v,e,w in zip(legal,erased,wrong))
        support_comparison(dec,t,model,mixed)
        error = np.zeros(m.size,dtype=np.uint8)
        for i,triple in enumerate(m.triples):
            for j,site in enumerate(triple):
                b = m.fixed+3*i*m.k+j
                h = m.k//2 if erased[site] else m.k*wrong[site]*int(mixed)
                error[b:b+3*h:3] = 1
        # Change the first free dense copy to make the true completion nonzero.
        error[m.c.rep*legal.index(1)] = 1
        for mark in (1,0):
            error[m.marker] = mark
            rhs = syndrome(M,error)
            rep = representative(m,rhs)
            assert next(chain_guesses(m,rep))==model
            # Only the literal syndrome and the public layout below.
            out = dec.recover(m,rhs)
            assert out==(mark,"verified",1)
            assert int(error.sum())==1056*256+132*512*int(mixed)+1+mark
            print("native",m.size,m.t,mixed,int(error.sum()),out)


if __name__=="__main__":
    rates()
    projected()
    physical()
