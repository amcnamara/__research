"""Test equal-sized guarded and eighth-layer measurements on the supplied numbered frame.

Use the actual two splits, probe reserve, every disjoint pair and two lifted
words per input. These controls grant acquisition of the clause carrier.
"""
import gc
from math import prod
from random import Random

import networkx as nx
import numpy as np

from check_distant_marker_switch_with_the_measured_prism_bundles import carrier
from check_the_guarded_split_twice_at_the_numbered_prism_marker import (
    data, linear_marker, truth, verify)
from exact_counts_from_competing_prism_path_bounds import ExactPaths
from keeping_the_paths_away_from_the_prism_marker import sectors,signed,system
from pricing_open_implication_paths_at_a_numbered_prism_marker import members
from reading_the_guarded_split_twice_at_the_numbered_prism_marker import InnerSplit
from receiving_colored_prism_joins_from_numbered_measurements import ReceivedJoin


def test(model,guard,h,tails,cnf,pad):
    p = model.program
    job,reader,obs,tap = carrier(p)
    rec = ReceivedJoin(reader,{},obs,tap)
    inv = int(p.inverted)
    first = rec.triples[:3]
    assert rec.program==p and rec.inverted==inv and rec.unit==job.ground_factor
    assert (rec.triples,rec.marker)==(data(model).triples,1-inv)
    print("guard,sign,N,checks,tap,first",guard,inv,rec.law.N,len(obs),tap,first,flush=True)
    n = rec.law.N
    factor = rec.unit*rec.fiber.lift_count
    rng = Random(1606)
    if guard:
        entry,solutions = verify(model,rec,truth(2,cnf,pad))
        assert all((a,b)==(0,j) and c//3!=0 for j,(a,b,c) in enumerate(first))
        counts = 1,len(solutions)
        picks = entry.g.lift(entry.g.default),next(entry.selected())
    else:
        assert first==tuple((0,b,b) for b in range(3*(h.n+3),3*(h.n+4)))
        try:
            InnerSplit(rec.triples,rec.marker,inv)
        except ValueError as exc:
            assert "local endpoint" in str(exc)
        else:
            raise AssertionError("guard row should be rejected")
        exact = ExactPaths(rec.triples,rec.marker)
        flag,_ = exact.data.mark
        roots = [exact.owner[i] for i in exact.data.require[flag]]
        graph = nx.Graph((i,j) for i,row in enumerate(exact.adj) for j in members(row))
        assert graph.has_edge(*roots)
        contacts = {i for _,i in exact.delete}
        distances = nx.multi_source_dijkstra_path_length(graph,roots)
        assert not exact.disabled and len(contacts)==2 and all(distances[i]==8 for i in contacts)
        (a,b),(c,d)=sectors(8,1)
        k=prod(t+1 for t in tails)
        counts = a*a+k*c*c, 2*(a*b+k*c*d)
        assert exact.counts==counts[::1-2*inv] and min(counts)>1
        picks = [exact.draw(rng,bit=i^inv) for i in (0,1)]
    print("XOR counts, common exponent of 2",counts,(factor & -factor).bit_length()-1,flush=True)
    assert rec.floor_counts(counts[::1-2*inv])==tuple(factor*z for z in counts)
    # Compare masses before forming huge fractions and computing a gcd.
    q = rec.law.q
    assert rec.fiber.logical_count <= 1 << n
    assert q.numerator << (4*n) < q.denominator
    for bit,selection in enumerate(picks):
        named = rec.lift(selection,rng)
        buf = np.frombuffer(named.to_bytes((30*n+7)//8,"little"),dtype=np.uint8)
        w = 1^np.unpackbits(buf,bitorder="little")[:30*n]
        assert all(w[i-1]^w[j-1]==z for (i,j),z in obs)
        spins = w.reshape(n,30).sum(1)%2
        spin = int.from_bytes(np.packbits(spins,bitorder="little").tobytes(),"little")
        assert rec.law.energy(spin)==rec.law.floor
        pair = tuple(int(w[i-1]) for i in tap)
        assert pair[0]^pair[1]==bit
        print("checked sector",bit,pair,flush=True)


    return n,len(obs),rec.unit,rec.fiber.lift_count,tap


def compare():
    # Same prism, registered temperature and common unit. One unary
    # descendant per level keeps all measured rows explicit.
    tails=(1,1)
    h=system(nx.cycle_graph(3),0,tails,depth=8,arity=1,copies=0)
    cnf=((1,2),)
    pad=1
    g=linear_marker(2,cnf,pad,triads=True,pad_to=2*h.n)
    runs=[]
    for model in (g,signed(h,False),signed(h,True)):
        runs.append(test(model,model is g,h,tails,cnf,pad))
        gc.collect()
    assert runs[0]==runs[1] and runs[0][:-1]==runs[2][:-1]
    assert runs[0][-1]!=runs[2][-1]


if __name__=="__main__":
    gc.disable()
    compare()
