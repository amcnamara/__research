"""Numbered two-tap check. The same five-cell files have three different flag graphs."""

from fractions import Fraction as F
from hashlib import sha256
from random import Random
from sys import argv

from check_two_route_marker_odds_without_counting_prism_completions import (
    complete, flags, issue, routed,
)
from eight_layers_of_weighted_flags_at_the_two_route_prism_marker import estimate_received
from packed_numbered_prism_three_cycle_inputs import PackedReader,emit_series
from receiving_colored_prism_joins_from_numbered_measurements import ReceivedJoin
from shared_color_completions_at_the_prism_marker import SharedColorTable
from two_route_marker_odds_without_counting_prism_completions import estimate


def switches():
    square = flags([(0,1),(2,),(0,2),(1,3),(2,3)])
    triangle = flags([(0,1),(0,),(0,2),(1,2),(0,1)])
    forced,_ = routed([(0,0,False)]*3+[(1,0,True),(1,0,False)])
    rng = Random(1347)
    for family,t,mark,z in (
            ("square",square,0,(7,5)), ("triangle",triangle,0,(3,4)),
            ("forced",forced,0,(2,2)), ("forbidden",forced,2,(4,0))):
        table = SharedColorTable(t,mark)
        assert table.counts()==z
        for bit in (0,1):
            if z[bit]:
                g = issue(t,mark,set(table.draw(rng,bit=bit)))
                assert g.inverted==bit
                yield family,g,z


def replay(decorated):
    jobs = list(switches())
    rows,pins,series = emit_series((g for _,g,_ in jobs),decorated,166232)
    print("print",decorated,len(rows),sha256(memoryview(rows)).hexdigest(),len(pins),flush=True)
    reader = PackedReader(rows)
    rng = Random(1523)
    signatures = set()
    for (family,g,z),(pairs,tap) in zip(jobs,series,strict=True):
        # All hidden flag information is withheld through the coin and its actual draw.
        model = ReceivedJoin(reader,pins,pairs,tap)
        bounds,coin = estimate_received(model)
        result = coin.draw(rng)
        old,prior = estimate(model)
        table = SharedColorTable(model.triples,model.marker)
        assert model.program==g and table.counts()==z
        assert model.inverted==g.inverted
        lo,hi = model.interval(z)
        assert max(abs(coin.probability()-p) for p in (lo,hi))<=coin.error<F(1,4)
        assert max(abs(prior.probability()-p) for p in (lo,hi))<=prior.error<F(1,4)
        assert coin.error<=prior.error
        if family=="square":
            assert coin.error<F(1,30000) and prior.error>F(1,50)
            if g.inverted==int(decorated):
                complete(reader,model,pins,pairs,tap,table,z,rng)
        if family=="triangle":
            assert sorted(bounds.activity)==[F(1,2),1]
        if family in ("forced","forbidden"):
            assert sorted(bounds.activity)==[0,1]
        signatures.add((family,model.inverted))
        print("received",family,g.inverted,reader.n,len(pairs),tap,old.refined,
              bounds.refined,coin.ones,coin.bits,result,flush=True)
    assert len(signatures)==7


if __name__=="__main__":
    for mode in argv[1:] or ("bare","decorated"):
        if mode not in ("bare","decorated"):
            raise ValueError("unknown layout")
        replay(mode=="decorated")
