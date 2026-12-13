"""Original unordered two-address program in the known canonical pinned frame."""
from fractions import Fraction
from itertools import product
from types import SimpleNamespace

from check_horn_search_across_many_prism_selectors import (
    BoundaryPair,HornPair,branch_measure,counts,specimen)
from named_pair_checks_for_binary_components_of_prism_guards import hidden
from numbered_measurements_for_unbalanced_prism_guards import (
    COLD_CELL,CheckBundles,all_pivots_true,data,first_code,grid_weight,receive)


def read(size,pairs,tap):
    program = receive(size,pairs,tap)
    rec = data(SimpleNamespace(program=program))
    try:
        BoundaryPair(rec)
    except ValueError as exc:
        assert "no accepted two-selector" in str(exc)
    else:
        raise AssertionError("earlier projection accepted")
    pair = HornPair(rec)
    scope,h = pair.other.parts[0]
    assert scope is None and len(h.sites)==6 and len(h.names)==7
    first = next(pair.other.inputs(),None)
    assert 0<grid_weight(COLD_CELL)<Fraction(1,128)
    # Only the short-coin guarantee uses this upper bound.
    rec.law = SimpleNamespace(N=size,q=Fraction(1,1<<(7*(2*size+31))))
    coin = pair.short_coin()
    # No pin hints went into the reader. Now exercise every local outcome.
    values = [pair.other.solve({2:a,3:b}) for a,b in product((0,1),repeat=2)]
    live = [v for v in values if v]
    assert bool(live)==bool(first)
    pack = CheckBundles(program)
    for i,sel in enumerate(first_code(rec,pair.g,live)):
        outcome = int(i!=0)
        assert pack.verify(sel,outcome)==(0,outcome)
    print("bundles, observations, tap, inversion, labels, pin quota, chart, short bits",
          size,len(pairs),tap,rec.inverted,len(rec.triples),branch_measure(rec),h.high,coin.bits,flush=True)
    return live,coin


if __name__=="__main__":
    all_pivots_true()
    for bad in (False,True):
        n,rows,_ = specimen(4,0,bad)
        marked = counts(4,0,bad)
        W = sum(marked.values())
        for inv in (False,True):
            witnesses,coin = read(*hidden(n,rows,inv))
            assert {w[:4] for w in witnesses}==set(marked)
            for w in witnesses:
                assert all(any(w[abs(t)-1]==(t>0) for t in c) for c in rows)
            assert abs(coin.probability()-Fraction(W,1+W))+Fraction(1,1<<8192)<=coin.error<Fraction(1,4)
            print("counts",marked,W,flush=True)
