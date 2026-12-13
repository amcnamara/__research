"""Unordered two-name comparisons on the six-effect numbered prism control."""
from fractions import Fraction
from itertools import product
from types import SimpleNamespace

from branching_on_visible_binary_effects_in_prism_guards import EffectPair
from check_visible_binary_effects_in_prism_guards import (
    BinaryPair, branch_measure, tiny, tiny_count)
from named_pair_checks_for_binary_components_of_prism_guards import hidden
from numbered_measurements_for_unbalanced_prism_guards import (
    COLD_CELL, CheckBundles, all_pivots_true, data, first_code, grid_weight, receive)
from reaching_a_late_exhaustive_search_on_the_guarded_prism import LatePair


def read(size,pairs,tap):
    decoded = receive(size,pairs,tap)
    rec = data(SimpleNamespace(program=decoded))
    for prior,message in ((BinaryPair,"no successful joint branch"),
                          (LatePair,"no certified split")):
        try:
            prior(rec)
        except ValueError as err:
            assert message in str(err)
        else:
            raise AssertionError("earlier reader accepted")
    pair = EffectPair(rec)
    assert pair.other.stats["effects"]==6
    first = next(pair.other.inputs(),None)
    assert 0<grid_weight(COLD_CELL)<Fraction(1,128)
    # As in the earlier numbered control, only a certified upper bound
    # on q is needed to run short_coin. No finite-temperature samples.
    rec.law = SimpleNamespace(N=size,q=Fraction(1,1<<(7*(2*size+31))))
    coin = pair.short_coin()
    # These two pin positions exercise all four choices. Neither the
    # effect search nor its short coin takes them as input.
    words = [pair.other.solve({36:x,37:y}) for x,y in product((0,1),repeat=2)]
    assert all(bool(w)==bool(first) for w in words)
    codes = first_code(rec,pair.g,words if first else [])
    packing = CheckBundles(decoded)
    for i,sel in enumerate(codes):
        outcome = int(i!=0)
        assert packing.verify(sel,outcome)==(0,outcome)
    print("bundles, comparisons, tap, inv, labels, prior pins, effects, codes, short bits",
          size,len(pairs),tap,rec.inverted,len(rec.triples),branch_measure(rec),
          pair.other.stats,len(codes),coin.bits,flush=True)
    return words,coin


if __name__=="__main__":
    all_pivots_true()
    for negative in (False,True):
        n,rows = tiny(negative)
        u,v = tiny_count(rows)
        assert (u,v)==((0,0) if negative else (8,19404))
        W = u+3*v
        for inv in (False,True):
            words,coin = read(*hidden(n,rows,inv))
            for word in words:
                assert bool(word)==bool(W)
                if word:
                    assert all(any(word[abs(t)-1]==(t>0) for t in row) for row in rows)
            assert abs(coin.probability()-Fraction(W,1+W))+Fraction(1,1<<8192)<=coin.error<Fraction(1,4)
            print("independent marked count",W,flush=True)
