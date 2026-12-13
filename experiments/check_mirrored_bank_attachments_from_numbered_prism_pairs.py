"""Mirror checks at reduced branch and height on both signed numbered layouts."""

from fractions import Fraction as F
from hashlib import sha256
from random import Random
from sys import argv

import networkx as nx

from check_two_route_marker_odds_without_counting_prism_completions import complete
from eight_layers_of_weighted_flags_at_the_two_route_prism_marker import estimate_received
from packed_numbered_prism_three_cycle_inputs import PackedReader,emit_series
from receiving_colored_prism_joins_from_numbered_measurements import ReceivedJoin
from shared_color_completions_at_the_prism_marker import SharedColorTable
from two_arms_before_an_unrestricted_prism_bank import contacts,guarded_coin,ratio_counts
from unit_independent_sets_with_a_both_absent_prism_marker import unit_contacts


def jobs():
    for g,z,t in [(nx.empty_graph(1),2,2),(nx.path_graph(2),3,1)]:
        edges = contacts(g,1,t,0,b=1)
        u,v = ratio_counts(z,0,len(g),1,t,0,b=1)
        assert len(edges)==11 and (u,v)==(7,3+t)
        yield unit_contacts(edges).program,(2*u*v,u*u)


def replay(decorated):
    cases = list(jobs())
    rng = Random(307101)
    rows,pins,series = emit_series((p for p,_ in cases),decorated,391171)
    print("layout",decorated,len(rows),len(pins),sha256(memoryview(rows)).hexdigest(),flush=True)
    reader = PackedReader(rows)
    taps = set()
    for (p,z),(pairs,tap) in zip(cases,series,strict=True):
        rec = ReceivedJoin(reader,pins,pairs,tap)
        bound,coin = guarded_coin(rec,0)
        out = coin.draw(rng)
        _,prior = estimate_received(rec)
        _,deep = guarded_coin(rec,8)
        table = SharedColorTable(rec.triples,rec.marker)
        assert rec.program==p and rec.inverted and table.counts()==z
        assert bound.cells==11 and bound.kind=="00"
        assert deep.probability()<=F(z[0],sum(z))<deep.probability()+F(1,1<<deep.bits)
        assert max(coin.error,prior.error,deep.error)<F(1,4)
        for test in coin,prior,deep:
            assert max(abs(test.probability()-point) for point in rec.interval(z))<=test.error
        print("received",reader.n,len(pairs),tap,z,bound.refined,out,coin.bits,
              coin.ones,prior.ones,deep.ones,flush=True)
        taps.add(tap)
        complete(reader,rec,pins,pairs,tap,table,z,rng)
    assert len(taps)==1


if __name__=="__main__":
    for arg in argv[1:] or ("bare","decorated"):
        if arg not in ("bare","decorated"):
            raise ValueError("unknown layout")
        replay(arg=="decorated")
