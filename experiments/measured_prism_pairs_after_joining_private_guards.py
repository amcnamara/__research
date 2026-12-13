"""Predecoded bundle runs for grouped supports and unequal private multiplicities."""
from fractions import Fraction
from itertools import product
from types import SimpleNamespace

from intersecting_signed_attachments_on_the_same_three_guard_selectors import Joint,JointPair
from named_pair_checks_for_binary_components_of_prism_guards import hidden
from numbered_measurements_for_unbalanced_prism_guards import (
    COLD_CELL,CheckBundles,all_pivots_true,data,first_code,grid_weight,receive)
from reaching_a_late_exhaustive_search_on_the_guarded_prism import LatePair
from tripartite_prism_groups_on_a_cubic_torus import (
    OrderedPair,branch_measure,one,twins,weights)


def measured(n,pairs,tap):
    prog = receive(n,pairs,tap)
    rec = data(SimpleNamespace(program=prog))
    for prior,why in ((OrderedPair,"no certified selector-first"),(LatePair,"no certified split")):
        try:
            prior(rec)
        except ValueError as err:
            assert why in str(err)
        else:
            raise AssertionError("older receiver passed")
    pair = JointPair(rec)
    rule = pair.other.parts[0][1]
    assert isinstance(rule,Joint)
    first = next(pair.other.inputs(),None)
    assert 0<grid_weight(COLD_CELL)<Fraction(1,128)
    # Only the registered short-coin bound uses this upper enclosure.
    rec.law = SimpleNamespace(N=n,q=Fraction(1,1<<(7*(2*n+31))))
    coin = pair.short_coin()
    # Check a restored primary at every admitted selector assignment.
    words = []
    for bits in product((0,1),repeat=len(rule.names)):
        word = pair.other.extension(bits)
        if word is not None:
            words.append(word)
    assert bool(first)==bool(words)
    packed = CheckBundles(prog)
    for i,picks in enumerate(first_code(rec,pair.g,words)):
        z = int(i!=0)
        assert packed.verify(picks,z)==(0,z)
    print("bundles, observations, tap, inverted, labels, older price, forced, equations, lifts, short bits",
          n,len(pairs),tap,rec.inverted,len(rec.triples),branch_measure(rec),
          rule.fixed,rule.rows,len(words),coin.bits,flush=True)
    return rec.inverted,words,coin


if __name__=="__main__":
    all_pivots_true()
    for kind in ("one","yes","no"):
        K = 3 if kind=="one" else 4
        size,rows = one() if K==3 else twins(kind=="yes")
        table = weights(kind)
        W = sum(table.values())
        for inv in (False,True):
            sign,words,coin = measured(*hidden(size,rows,inv))
            assert sign==inv and {w[:K] for w in words}==set(table)
            assert all(all(any(w[abs(t)-1]==(t>0) for t in c) for c in rows) for w in words)
            assert abs(coin.probability()-Fraction(W,1+W))+Fraction(1,1<<8192)<=coin.error<Fraction(1,4)
            print(kind,W,flush=True)
