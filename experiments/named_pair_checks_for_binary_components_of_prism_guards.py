"""Both tap signs from unordered measurements in the canonical numbered frame."""
from fractions import Fraction
from itertools import product
from types import SimpleNamespace

import numpy as np

from branching_on_few_assignments_of_a_binary_prism_component import BinaryPair
from check_few_assignments_of_a_binary_prism_component import (
    count, specimen, cell, truth, branch_measure, CombinedPair)
from numbered_measurements_for_unbalanced_prism_guards import (
    COLD_CELL, CheckBundles, actual_program, all_pivots_true, data, first_code,
    grid_weight, measurements, receive)
from reaching_a_late_exhaustive_search_on_the_guarded_prism import LatePair


def reference(rows):
    # First two cells force both switches off. Enumerate the three independent
    # cell words against all nine exceptional ternaries, including both signs.
    external = [c for c in rows if len(c)==3 and abs(c[0]) in (28,29)
                and max(map(abs,c[1:]))<=27]
    assert len(external)==9
    support = truth(9,cell(),0)
    total = 0
    for a,b,c in product(support,repeat=3):
        bits = a | b<<9 | c<<18
        total += all(any((bits>>(abs(t)-1))&1==(t>0) for t in row) for row in external)
    return total


def hidden(n,clauses,inv):
    program = actual_program(n,clauses,inv)
    size,pairs,tap = measurements(program)
    rng = np.random.default_rng(7131+int(inv))
    rng.shuffle(pairs)
    pairs[::2,:2] = pairs[::2,1::-1].copy()
    return size,pairs,tap[::-1]


def read(size,pairs,tap):
    decoded = receive(size,pairs,tap)
    rec = data(SimpleNamespace(program=decoded))
    try:
        CombinedPair(rec)
    except ValueError as err:
        assert "no strict combined drop" in str(err)
    else:
        raise AssertionError("old branch accepted")
    try:
        LatePair(rec)
    except ValueError as err:
        assert "no certified split" in str(err)
    else:
        raise AssertionError("free half accepted")
    pair = BinaryPair(rec)
    word = next(pair.other.inputs(),None)
    assert 0<grid_weight(COLD_CELL)<Fraction(1,128)
    # Use a certified upper bound only for the short coin test.
    rec.law = SimpleNamespace(N=size,q=Fraction(1,1<<(7*(2*size+31))))
    coin = pair.short_coin()
    codes = first_code(rec,pair.g,[] if word is None else [word])
    packing = CheckBundles(decoded)
    for i,sel in enumerate(codes):
        assert packing.verify(sel,i)==(0,i)
    print("inversion, labels, prior pins, settings, accepted, short bits",
          rec.inverted,len(rec.triples),branch_measure(rec),pair.other.stats,
          int(word is not None),coin.bits,flush=True)
    return word,coin


if __name__=="__main__":
    all_pivots_true()
    for negative in (False,True):
        n,rows,_,_ = specimen(1,negative,True)
        W = reference(rows)
        assert W==count(1,negative,True)
        for inv in (False,True):
            word,coin = read(*hidden(n,rows,inv))
            assert bool(word)==bool(W)
            if word:
                assert all(any(word[abs(t)-1]==(t>0) for t in row) for row in rows)
            assert abs(coin.probability()-Fraction(W,1+W))+Fraction(1,1<<8192)<=coin.error<Fraction(1,4)
            print("independent count",W,flush=True)
