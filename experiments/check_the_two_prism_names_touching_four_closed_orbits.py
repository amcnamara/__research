"""Same measured frame, four actual orbits and a count benchmark on both signs."""
from fractions import Fraction as F
from random import Random

import networkx as nx
import numpy as np

from check_distant_marker_switch_with_the_measured_prism_bundles import carrier
from check_vacancy_ratios_at_four_prism_orbits import paths
from exact_counts_from_competing_prism_path_bounds import ExactPaths
from four_closed_orbits_at_one_measured_prism_triangle import FourContacts
from one_open_triangle_at_the_degree_six_prism_marker import signed
from receiving_colored_prism_joins_from_numbered_measurements import ReceivedJoin


def test(inv):
    h = paths(nx.empty_graph(4),((0,1,2,3),(0,1),(2,3)))
    p = signed(h,inv).program
    job,reader,obs,tap = carrier(p)
    rec = ReceivedJoin(reader,{},obs,tap)
    assert rec.program==p and rec.inverted==inv
    method = FourContacts(rec.triples,rec.marker)
    assert len(method.contacts)==4 and method.ratios.stats['common']==4
    coin = method.coin(rec)
    s = ExactPaths(rec.triples,rec.marker)
    target = 23,3
    assert s.counts==(target[::-1] if inv else target)
    factor = job.ground_factor*rec.fiber.lift_count
    assert rec.floor_counts(s.counts)==tuple(x*factor for x in target)
    # Compare the thermal envelope before multiplying out the common physical
    # lift. Avoid two gcd calls on the resulting multi-million-bit fractions.
    q = rec.law.q
    assert rec.fiber.logical_count*q.numerator << coin.bits < sum(target)*rec.unit*q.denominator
    ground = F(target[1],sum(target))
    assert abs(coin.probability()-ground)+F(1,1<<coin.bits)<=coin.error<F(1,4)
    n = rec.law.N
    rng = Random(9001)
    print("inv,N,observations,tap,label,rate,error,sample",inv,n,len(obs),tap,s.counts,
          float(coin.probability()),float(coin.error),coin.draw(rng),flush=True)
    for b in (0,1):
        named = rec.lift(s.draw(rng,bit=b^inv),rng)
        a = np.frombuffer(named.to_bytes((30*n+7)//8,"little"),dtype=np.uint8)
        x = 1^np.unpackbits(a,bitorder="little")[:30*n]
        assert all(x[i-1]^x[j-1]==z for (i,j),z in obs)
        out = tuple(int(x[i-1]) for i in tap)
        assert out[0]^out[1]==b
        spin = int.from_bytes(np.packbits(x.reshape(n,30).sum(1)%2,bitorder="little").tobytes(),"little")
        assert rec.law.energy(spin)==rec.law.floor
        print("exact sector witness",b,out,flush=True)


if __name__=="__main__":
    test(False)
    test(True)
