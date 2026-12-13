"""Acquire both signed taps from shuffled bundle comparisons with implicit templates."""
from fractions import Fraction
from types import SimpleNamespace

from private_release_cells_at_the_prism_marker import (
    First,HornPair,OrderedPair,branch_measure,ok,small,total)
from named_pair_checks_for_binary_components_of_prism_guards import hidden
from numbered_measurements_for_unbalanced_prism_guards import (
    COLD_CELL,CheckBundles,all_pivots_true,data,first_code,grid_weight,receive)
from reaching_a_late_exhaustive_search_on_the_guarded_prism import LatePair


def measured(n,pairs,tap):
    prog = receive(n,pairs,tap)
    rec = data(SimpleNamespace(program=prog))
    for prior,why in [(HornPair,"no certified common"),(LatePair,"no certified split")]:
        try:
            prior(rec)
        except ValueError as exc:
            assert why in str(exc)
        else:
            raise AssertionError("earlier reader passed")
    pair = OrderedPair(rec)
    rule = pair.other.parts[0][1]
    assert isinstance(rule,First)
    w = next(pair.other.inputs(),None)
    # Supply a calibrated upper bound only for the deterministic short-coin check.
    assert 0<grid_weight(COLD_CELL)<Fraction(1,128)
    rec.law = SimpleNamespace(N=n,q=Fraction(1,1<<(7*(2*n+31))))
    coin = pair.short_coin()
    verifier = CheckBundles(prog)
    for marked,cover in enumerate(first_code(rec,pair.g,[] if w is None else [w])):
        assert verifier.verify(cover,marked)==(0,marked)
    print("free bundles, measured pairs, tap, inversion, labels, earlier pins, first names, rules, bits",
          n,len(pairs),tap,rec.inverted,len(rec.triples),branch_measure(rec),pair.other.order[:6],
          rule.rules,coin.bits,flush=True)
    return rec.inverted,w,coin


if __name__=="__main__":
    all_pivots_true()
    for kind in ("release","absent","present"):
        size,clauses = small(kind)
        W = total(kind)
        for inv in (False,True):
            sign,word,coin = measured(*hidden(size,clauses,inv))
            assert sign==inv and bool(word)==bool(W)
            if word:
                assert all(ok(c,word) for c in clauses)
            assert abs(coin.probability()-Fraction(W,1+W))+Fraction(1,1<<8192)<=coin.error<Fraction(1,4)
            print(kind,W,None if not word else word[:8],flush=True)
