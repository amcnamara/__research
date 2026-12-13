"""Check both orientations, four forced-zero inactive keys and exact floor witnesses."""
from fractions import Fraction as F
from random import Random

import networkx as nx
import numpy as np

from check_distant_marker_switch_with_the_measured_prism_bundles import carrier
from check_vacancy_ratios_at_four_prism_orbits import paths
from exact_counts_from_competing_prism_path_bounds import ExactPaths
from four_closed_orbits_at_one_measured_prism_triangle import FourContacts
from one_open_triangle_at_the_degree_six_prism_marker import Split,vacancy_probe
from one_inactive_distribution_at_five_closed_prism_contacts import FiveContacts,MixedTap
from receiving_colored_prism_joins_from_numbered_measurements import ReceivedJoin


def repeated(inv):
    h = paths(nx.empty_graph(5),((0,1,2,3,4),(1,2),(0,3,4,0)))
    rows = list(vacancy_probe(h).rows)
    a = 9*(h.n+3)+1
    j = rows.index((a,a+1,a+2))
    rows[0],rows[j] = rows[j],rows[0]
    return Split(rows,inverted=inv,by_color=True).program


def run(inv):
    p = repeated(inv)
    job,reader,obs,tap = carrier(p)
    rec = ReceivedJoin(reader,{},obs,tap)
    assert rec.program==p and rec.inverted==inv and rec.unit==job.ground_factor
    try:
        FourContacts(rec.triples,rec.marker)
    except ValueError as err:
        assert "free closed" in str(err)
    else:
        raise AssertionError("old decision should fail")
    try:
        MixedTap(rec.triples,rec.marker)
    except ValueError as err:
        assert "at most four" in str(err)
    else:
        raise AssertionError("old contact limit bypassed")
    m = FiveContacts(rec.triples,rec.marker)
    exact = ExactPaths(rec.triples,rec.marker)
    a,b = exact.counts
    # The all-singleton default has physical XOR zero. The ordinary
    # marker is the singleton, the inverted one is silent.
    assert (a,b)==((25,28) if inv else (28,25))
    assert m.interval==(F(b,a+b),)*2
    assert m.vacant.total()==6 and m.live.total()==2 and m.active.total()==5
    assert any(0<m.live[d]<m.vacant[d] for d in m.live)
    assert m.absence==(F(28,53),)*2
    n = rec.law.N
    factor = rec.unit*rec.fiber.lift_count
    assert rec.floor_counts((a,b))==(28*factor,25*factor)
    coin = m.coin(rec)
    assert rec.fiber.logical_count*rec.law.q.numerator << coin.bits < 53*rec.unit*rec.law.q.denominator
    assert abs(coin.probability()-F(25,53))+F(1,1<<coin.bits)<=coin.error<F(1,4)
    rng = Random(165213)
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
