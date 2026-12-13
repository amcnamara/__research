"""Actual first edge, one fixed shifted prism file, two legal unit conflict graphs."""

from fractions import Fraction as F
from hashlib import sha256
from random import Random

import numpy as np

from packed_numbered_prism_three_cycle_inputs import PackedReader,emit_series,repair,to_int
from receiving_colored_prism_joins_from_numbered_measurements import ReceivedJoin
from rotations_of_two_routed_colors_at_ranked_prism_joins import RoutedLatin
from two_route_marker_odds_without_counting_prism_completions import estimate
from unit_independent_sets_with_a_both_absent_prism_marker import unit_contacts,favored_neighbors


def fixed_default(reader,model):
    # The first slot of each recovered first-class row is selected by the common default.
    x = model.lift(range(0,len(model.triples),3),Random(177))
    x = repair(reader,model,x)
    n = reader.native
    raw = np.unpackbits(np.frombuffer(x.to_bytes((len(n.sites)+7)//8,"little"),
                                      dtype=np.uint8),bitorder="little")
    # Each whole-link target can be placed on just its least physical lane.
    for i,block in enumerate(model.fiber.bundles):
        if i in model.fiber.singles or i==model.fiber.probe[0]:
            continue
        ids = np.asarray(block)
        p = np.bitwise_xor.reduce(raw[ids])
        raw[ids]=0
        raw[ids.min()]=p
    return to_int(raw)


def check(decorated,d):
    source = [unit_contacts(e) for e in favored_neighbors(d)]
    assert source[0].default==source[1].default
    assert source[0].program.default==source[1].program.default
    assert source[0].program.ground(source[0].program.default)==source[1].program.ground(source[1].program.default)
    data,pins,series = emit_series([x.program for x in source],decorated,909700+d+int(decorated))
    files = list(series)
    tap = files[0][1]
    assert tap==files[1][1]
    print("layout, d, printed, sha, pins, measured, probe",decorated,d,len(data),
          sha256(memoryview(data)).hexdigest(),len(pins),len(files[0][0]),tap,flush=True)
    reader = PackedReader(data)
    R = 2*reader.n+31
    P = len(reader.native.variable)+int(reader.native.variable.sum())*(R-1)
    print("N, R, P",reader.n,R,P,flush=True)

    def score(x,pairs,want):
        a,bits = reader.native.complete(x)
        assert all(bits[n]==v for n,v in pins.items())
        assert all(bits[u]^bits[v]==z for (u,v),z in pairs)
        assert bits[tap[0]]^bits[tap[1]]==want
        b,c = reader.native.prices(bits,R)
        assert a==b and 16*c<45*P
        return a,c

    intervals = []
    for i,(obs,other) in enumerate(files):
        model = ReceivedJoin(reader,pins,obs,other)
        assert model.program==source[i].program and model.inverted
        exact = RoutedLatin(model.triples,model.marker)
        q = d if i else 0
        assert exact.counts()==(2,1<<q)
        lo,hi = model.interval(exact.counts())
        intervals.append((lo,hi))
        p = F(2,2+(1<<q))
        assert lo<=p<=hi and hi-lo<F(1,1<<2000)
        bound,coin = estimate(model)
        assert bound.kind=="00" and bound.degree==(q,q)
        assert abs(coin.probability()-p)<=coin.error
        print("input, counts, XOR, upper coin, upper error",i,exact.counts(),p,
              round(float(coin.probability()),8),round(float(coin.error),8),flush=True)
        if not i:
            default = fixed_default(reader,model)
            print("common costs",score(default,files[0][0]+files[1][0],0),flush=True)
        rng = Random(9810+2*i+int(decorated))
        for marked in (0,1):
            word = model.lift(exact.draw(rng,bit=marked),rng)
            print("input, selected, repaired scores",i,marked,
                  score(repair(reader,model,word),obs,1-marked),flush=True)
        del model
    assert (intervals[0][0]-intervals[1][1] > F(1,2))==(d>=4)


if __name__=="__main__":
    import sys
    check(bool(int(sys.argv[1])) if len(sys.argv)>1 else False,
          int(sys.argv[2]) if len(sys.argv)>2 else 4)
