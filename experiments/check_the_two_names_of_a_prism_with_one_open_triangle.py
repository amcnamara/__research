"""Decode shuffled signed measurements and score the energy and marker of each lift."""
from random import Random

import networkx as nx
import numpy as np

from check_distant_marker_switch_with_the_measured_prism_bundles import carrier
from exact_counts_from_competing_prism_path_bounds import ExactPaths
from one_open_triangle_at_the_degree_six_prism_marker import (
    CycleContacts,Split,contacts,signed,vacancy_probe)
from receiving_colored_prism_joins_from_numbered_measurements import ReceivedJoin


def miniature(enabled,inverted):
    # Transpose only the final singleton targets of two open paths.
    h = CycleContacts.triangle_system([5,8,4,3,0,7,6,1+int(enabled),2-int(enabled)])
    rows = list(vacancy_probe(h).rows)
    j = rows.index((136,137,138))
    assert rows[j]==(136,137,138)
    rows[0],rows[j] = rows[j],rows[0]
    return h,Split(rows,inverted=inverted,by_color=True)


def run(inv,enabled):
    if enabled is None:
        h = contacts(nx.cycle_graph(3),0,1,4)
        source = signed(h,inv)
        target = (4,15)
    else:
        h,source = miniature(enabled,inv)
        target = (1,3 if enabled else 0)
    p = source.program
    job,reader,obs,tap = carrier(p)
    rec = ReceivedJoin(reader,{},obs,tap)
    assert rec.program==p and rec.inverted==inv
    s = ExactPaths(rec.triples,rec.marker)
    assert len(s.breaks)==1 and len(s.paths)==3 and not s.disabled
    assert s.counts==(target[::-1] if inv else target)
    n = rec.law.N
    factor = rec.unit*rec.fiber.lift_count
    assert rec.floor_counts(s.counts)==tuple(x*factor for x in target)
    assert rec.unit==job.ground_factor
    assert rec.fiber.lift_count==1<<(29*(n-len(job.checks))-14)
    assert rec.fiber.logical_count*rec.law.q.numerator<<200 < rec.unit*rec.law.q.denominator
    print("sign, case, XOR, N, observations, tap",inv,enabled,target,n,len(obs),tap,flush=True)
    rng = Random(210784)
    def check(named,bit=None):
        a = np.frombuffer(named.to_bytes((30*n+7)//8,"little"),dtype=np.uint8)
        x = 1^np.unpackbits(a,bitorder="little")[:30*n]
        assert all(x[i-1]^x[j-1]==b for (i,j),b in obs)
        out = tuple(int(x[i-1]) for i in tap)
        assert bit is None or out[0]^out[1]==bit
        spin = int.from_bytes(np.packbits(x.reshape(n,30).sum(1)%2,bitorder="little").tobytes(),"little")
        assert rec.law.energy(spin)==rec.law.floor
        return out

    sample = [check(rec.lift(s.draw(rng,bit=b^inv),rng),b) for b in (0,1) if target[b]]
    sample.append(check(s.named(rec,rng)))
    print("taps by sector then thermal",sample,flush=True)


if __name__=="__main__":
    for enabled in (False,True,None):
        for inv in (False,True):
            run(inv,enabled)
