"""Check both orientations, two untouched endpoints and exact floor witnesses."""
from fractions import Fraction as F
from random import Random

import networkx as nx
import numpy as np

from check_distant_marker_switch_with_the_measured_prism_bundles import carrier
from check_vacancy_ratios_at_four_prism_orbits import paths
from exact_counts_from_competing_prism_path_bounds import ExactPaths
from one_open_triangle_at_the_degree_six_prism_marker import Split,vacancy_probe
from six_contacts_with_an_untouched_closed_prism_endpoint import Untouched
from two_untouched_targets_at_seven_prism_contacts import BothFree
from receiving_colored_prism_joins_from_numbered_measurements import ReceivedJoin


def repeated(inv):
    g = nx.Graph([(0,1),(0,2),(1,3),(4,5),(6,7),(7,8)])
    h = paths(g,((2,4,6),(3,8),(5,6,7)))
    rows = list(vacancy_probe(h).rows)
    a = 9*(h.n+27)+1
    j = rows.index((a,a+1,a+2))
    rows[0],rows[j] = rows[j],rows[0]
    return Split(rows,inverted=inv,by_color=True).program


def run(inv):
    p = repeated(inv)
    job,reader,obs,tap = carrier(p)
    rec = ReceivedJoin(reader,{},obs,tap)
    assert rec.program==p and rec.inverted==inv and rec.unit==job.ground_factor
    try:
        Untouched(rec.triples,rec.marker)
    except ValueError as err:
        assert "at most six" in str(err)
    else:
        raise AssertionError("old decision should fail")
    m = BothFree(rec.triples,rec.marker)
    exact = ExactPaths(rec.triples,rec.marker)
    a,b = exact.counts
    # The all-singleton default has physical XOR zero. The ordinary
    # marker is the singleton, the inverted one is silent.
    assert (a,b)==((168,132) if inv else (132,168))
    assert len(m.ports)==2
    assert m.keys.total()==9 and len(m.keys)==8 and len(m.contacts & set(m.ports))==0
    assert all(l<=F(132,300)<=u for l,u in m.choices)
    n = rec.law.N
    factor = rec.unit*rec.fiber.lift_count
    assert rec.floor_counts((a,b))==(132*factor,168*factor)
    coin = m.coin(rec)
    assert rec.fiber.logical_count*rec.law.q.numerator << coin.bits < 300*rec.unit*rec.law.q.denominator
    assert abs(coin.probability()-F(168,300))+F(1,1<<coin.bits)<=coin.error<F(2492,10000)
    rng = Random(84832)
    print("inv,N,checks,tap,counts,dyadic,error,sample",inv,n,len(obs),tap,(a,b),
          float(coin.probability()),float(coin.error),coin.draw(rng),flush=True)
    for bit in (0,1):
        named = rec.lift(exact.draw(rng,bit=bit^inv),rng)
        buf = np.frombuffer(named.to_bytes((30*n+7)//8,"little"),dtype=np.uint8)
        w = 1^np.unpackbits(buf,bitorder="little")[:30*n]
        assert all(w[i-1]^w[j-1]==z for (i,j),z in obs)
        spins = w.reshape(n,30).sum(1)%2
        spin = int.from_bytes(np.packbits(spins,bitorder="little").tobytes(),"little")
        assert rec.law.energy(spin)==rec.law.floor
        pair = tuple(int(w[i-1]) for i in tap)
        assert pair[0]^pair[1]==bit
        print("checked sector",bit,pair,flush=True)


if __name__=="__main__":
    run(False)
    run(True)
