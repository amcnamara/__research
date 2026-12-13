"""Unordered named endpoints and true joint-sector counts on calibrated three-cycle inputs."""
from fractions import Fraction
from random import Random
from types import SimpleNamespace

import networkx as nx

from check_a_single_service_exchange_in_the_three_partition_sat_prism import physical_frame
from check_disjoint_name_measurements_on_the_original_sat_prism import original_bits
from check_signed_continuations_on_numbered_prism_ports import COLD_CELL, grid_weight, triangle_rich_cubic
from check_three_positive_uses_at_two_unobserved_sat_names import folded
from few_field_draws_from_numbered_ornamented_sat_stars import acquire_ornaments
from linear_positive_triples_on_a_programmable_prism import LinearMarker, Split
from receiving_colored_prism_joins_from_numbered_measurements import ReceivedJoin
from shared_color_completions_at_the_prism_marker import SharedColorTable


def controls():
    # The two 12-block inputs of abacedcc.
    a = tuple(range(12))
    b = (0,1,2,3,10,11,6,8,4,7,5,9)
    c = (0,1,2,3,7,6,11,5,10,4,8,9)
    d = (*c[:8],c[11],c[9],c[10],c[8])
    for last in (c,d):
        rows = [tuple(x+1 for x in col[i::4]) for col in (a,b,last) for i in range(4)]
        rows[1] = tuple(sorted(rows[1],key=lambda x:(x>4,x!=10)))
        rows[0],rows[1] = rows[1],rows[0]
        yield Split(rows,by_color=True).program

def latin(n):
    # For each (i,j) use ordinary color i+j, except (0,1) uses the next block.
    rows = [[] for _ in range(9*n)]
    for s in range(n):
        for i in range(3):
            for j in range(3):
                z = (s+int((i,j)==(0,1))) % n
                r = (3*s+i, 3*n+3*s+j, 6*n+3*z+(i+j)%3)
                e = 1+9*s+3*i+j
                for a in r:
                    if i==j:
                        rows[a].insert(0,e)
                    else:
                        rows[a].append(e)
    assert rows[0][:2] == [1,2]
    return Split(rows, by_color=True).program


def scramble(program, seed):
    job = program.prism()
    native_frame = physical_frame(job)
    rng = Random(seed)
    for k in range(len(native_frame.native.mapping)):
        if rng.getrandbits(1):
            native_frame.native.mapping[k] *= -1
    measured,tap = job.physical(native_frame)
    measured = [(p[::-1] if rng.getrandbits(1) else p,t) for p,t in measured]
    rng.shuffle(measured)
    rich,_ = triangle_rich_cubic(job.prism)
    names = list(rich)
    rng.shuffle(names)
    renamed = nx.relabel_nodes(rich,dict(enumerate(names)))
    graph,nodes,ends = acquire_ornaments(renamed)
    N = len(rich)
    law = SimpleNamespace(n=len(job.prism),N=N,ends=ends,
                          shore=sum(y<<x for x,y in nx.bipartite.color(graph).items()),
                          uncut=0,field=0,q=grid_weight(COLD_CELL)**(2*N+31))
    # The receiver sees only its own graph traversal, with both internal symmetries scrambled.
    ref = SimpleNamespace(spins=law,nodes=nodes,gauge=dict(zip(names,native_frame.offsets)),
                          bundles=dict(zip(names,native_frame.masks)),sites=30*N,fixed_word=0)
    if seed == 2:
        ref.bundle_sites = {k: range(30*i,30*i+30) for i,k in enumerate(names)}
        del ref.bundles
    reader = SimpleNamespace(native=native_frame.native,condition=lambda pins:ref,read_pins=lambda x:x)
    return reader, measured, tap[::-1]


def check(reader, measurements, tap, model, pair, rng, *, full=False):
    exact = SharedColorTable(model.triples, model.marker)
    part = exact.table(range(len(model.triples)))
    assert part.total()==pair
    ground = model.floor_counts(pair)
    p = Fraction(ground[1],sum(ground))
    lo,hi = model.interval(pair)
    assert lo <= p <= hi and hi-lo < Fraction(1,1<<100)
    ordered = pair[::-1] if model.inverted else pair
    assert ground==tuple(x*model.unit*model.fiber.lift_count for x in ordered)
    for bit,n in enumerate(pair):
        for index in range(n if full else min(n,1)):
            chosen = exact.unrank(part,bit,index)
            w = model.lift(chosen,rng)
            bits = original_bits(reader,w)
            assert all(bits[s]^bits[t]==z for (s,t),z in measurements)
            assert bits[tap[0]]^bits[tap[1]] == bit^model.inverted
    return exact.peak


def test():
    rng = Random(21592)
    for no,g in enumerate(controls()):
        for seed in (713,2):
            reader, measurements, tap = scramble(g,seed)
            model = ReceivedJoin(reader,{},measurements,tap)
            assert model.program==g
            assert model.fiber.lift_count==1<<108620
            assert model.unit==2**108*3**6
            assert SharedColorTable(model.triples,model.marker,projected=True).counts()==(6,8)
            pair = 1,2-2*no
            peak = check(reader,measurements,tap,model,pair,rng,full=True)
            print("recovered",no,seed,pair,peak,model.marker,model.inverted,flush=True)
    for no in (0,1):
        g = LinearMarker(folded(no),folded=True,triads=True).program
        reader,measurements,tap = scramble(g,209)
        model = ReceivedJoin(reader,{},measurements,tap)
        assert model.program==g and model.inverted
        check(reader,measurements,tap,model,(2-2*no,1),rng,full=True)
        print("complemented",no,model.marker,model.inverted,flush=True)
    for n in (1,2,4):
        g = latin(n)
        reader,observations,tap = scramble(g,997)
        model = ReceivedJoin(reader,{},observations,tap)
        assert model.program==g
        peak = check(reader,observations,tap,model,(2**n,1),rng)
        print("ring",n,2**n,1,peak,flush=True)


if __name__=="__main__":
    test()
