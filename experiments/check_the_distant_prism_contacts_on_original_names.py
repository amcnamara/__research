"""Both signs at a distant contact through the measured carrier (frame supplied)."""
from fractions import Fraction as F
from random import Random

import networkx as nx
import numpy as np

from check_distant_marker_switch_with_the_measured_prism_bundles import carrier
from exact_counts_from_competing_prism_path_bounds import ExactPaths
from keeping_the_paths_away_from_the_prism_marker import FarContacts,system,signed
from receiving_colored_prism_joins_from_numbered_measurements import ReceivedJoin


def run(inv):
    h=system(nx.cycle_graph(3),0,[1,1],depth=9,arity=1,copies=1)
    p=signed(h,inv).program
    job,reader,obs,tap = carrier(p)
    rec = ReceivedJoin(reader,{},obs,tap)
    assert rec.program==p and rec.inverted==inv and rec.unit==job.ground_factor
    m = FarContacts(rec.triples,rec.marker)
    exact = ExactPaths(rec.triples,rec.marker)
    a,b = exact.counts
    assert (a,b)==((84040,67984) if inv else (67984,84040))
    assert len(m.breaks)==2 and len(m.direct)==1 and len(m.contacts)==3
    assert m.interval[0]<=F(b,a+b)<=m.interval[1]
    n = rec.law.N
    factor = rec.unit*rec.fiber.lift_count
    assert rec.floor_counts((a,b))==(67984*factor,84040*factor)
    coin = m.coin(rec)
    assert rec.fiber.logical_count*rec.law.q.numerator << coin.bits < 152024*rec.unit*rec.law.q.denominator
    assert abs(coin.probability()-F(84040,152024))+F(1,1<<coin.bits)<=coin.error<F(2492,10000)
    rng = Random(84833)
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
    # The two large observation dictionaries are acyclic. Collect cyclic
    # garbage between layouts instead of repeatedly scanning both during a lift.
    import gc
    gc.disable()
    run(False)
    gc.collect()
    run(True)
