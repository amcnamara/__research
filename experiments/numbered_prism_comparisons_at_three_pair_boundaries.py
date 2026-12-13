"""Two-selector case from unordered measurements in a predecoded frame."""
from fractions import Fraction
from itertools import product
from types import SimpleNamespace

from check_two_selector_boundaries_in_a_prism_guard import (
    BoundaryPair,EffectPair,branch_measure,triangle,truth,cell)
from named_pair_checks_for_binary_components_of_prism_guards import hidden
from numbered_measurements_for_unbalanced_prism_guards import (
    COLD_CELL,CheckBundles,all_pivots_true,data,first_code,grid_weight,receive)
from reaching_a_late_exhaustive_search_on_the_guarded_prism import LatePair


def read(size,pairs,tap):
    decoded = receive(size,pairs,tap)
    rec = data(SimpleNamespace(program=decoded))
    for prior,message in ((EffectPair,"no affordable list of binary effects"),
                          (LatePair,"no certified split")):
        try:
            prior(rec)
        except ValueError as err:
            assert message in str(err)
        else:
            raise AssertionError("earlier guard procedure accepted")
    pair = BoundaryPair(rec)
    scope,ch = pair.other.parts[0]
    assert scope is None and len(ch.names)==6 and len(ch.pieces)==3
    first = next(pair.other.inputs(),None)
    assert 0<grid_weight(COLD_CELL)<Fraction(1,128)
    # This upper bound suffices only for the short-coin test.
    rec.law = SimpleNamespace(N=size,q=Fraction(1,1<<(7*(2*size+31))))
    coin = pair.short_coin()
    words = [pair.other.solve({36:x,37:y}) for x,y in product((0,1),repeat=2)]
    assert all(bool(w)==bool(first) for w in words)
    codes = first_code(rec,pair.g,words if first else [])
    packing = CheckBundles(decoded)
    for i,sel in enumerate(codes):
        outcome = int(i!=0)
        assert packing.verify(sel,outcome)==(0,outcome)
    print("size, comparisons, tap, inverted, labels, old quota, constraints, words, coin bits",
          size,len(pairs),tap,rec.inverted,len(rec.triples),branch_measure(rec),
          ch.project({})[0][len(ch.inside):],len(codes),coin.bits,flush=True)
    return words,coin


if __name__=="__main__":
    all_pivots_true()
    sheet = truth(9,cell(),0)
    final = [w for w in sheet if w>>1&1 and w>>4&1 and not w>>7&1]
    assert (len(sheet),len(final))==(42,7)
    for bad in (False,True):
        n,rows,_ = triangle(bad)
        W = 0 if bad else len(sheet)**2*len(final)*16
        for inv in (False,True):
            words,coin = read(*hidden(n,rows,inv))
            for word in words:
                assert bool(word)==bool(W)
                if word:
                    assert all(any(word[abs(t)-1]==(t>0) for t in row) for row in rows)
            assert abs(coin.probability()-Fraction(W,1+W))+Fraction(1,1<<8192)<=coin.error<Fraction(1,4)
            print("independent count",W,flush=True)
