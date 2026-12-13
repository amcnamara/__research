"""Probe the ordered physical linkage, including gauge changes and two-color perfect matchings."""
from collections import Counter
from fractions import Fraction
from random import Random
from types import SimpleNamespace

import networkx as nx

from check_a_single_service_exchange_in_the_three_partition_sat_prism import physical_frame
from check_disjoint_name_measurements_on_the_original_sat_prism import original_bits
from check_three_positive_uses_at_two_unobserved_sat_names import folded
from linear_positive_triples_on_a_programmable_prism import LinearMarker, Program
from perfect_matchings_in_received_exact_one_prism_ports import exact_permanent
from reading_linear_prism_successors_from_ordered_comparisons import (
    LinearShore, OrderedLinearReference, acquired_links, shape)


def model(program,seed):
    job = program.prism()
    frame = physical_frame(job)
    rng = Random(seed)
    # Scramble every physical sign again. Correct all targets on the new names.
    for k in range(len(frame.native.mapping)):
        if rng.getrandbits(1):
            frame.native.mapping[k] *= -1
    measured,tap = job.physical(frame)
    # Independently permute lanes inside each packet, reverse some pairs.
    data = []
    for start in range(0,len(measured),30):
        rows = list(measured[start:start+30])
        rng.shuffle(rows)
        data.extend((pair[::-1] if rng.getrandbits(1) else pair,b) for pair,b in rows)
    n = len(frame.masks)
    law = SimpleNamespace(n=len(job.prism),N=n,ends=list(job.prism.edges()),
                          shore=sum(y<<x for x,y in nx.bipartite.color(job.prism).items()),
                          uncut=0,field=0,q=Fraction(1,1<<(2*n)))
    ref = SimpleNamespace(spins=law,nodes=range(n),gauge=frame.offsets,bundles=frame.masks,
                          pinned=0,pivots={i:1<<(30*i) for i in range(n)},sites=30*n,fixed_word=0)
    reader = SimpleNamespace(native=frame.native,condition=lambda pins:ref,read_pins=lambda x:x)
    links,probe = acquired_links(frame.native,ref,data,tap)
    assert probe==job.probe
    assert [(set((u,v)),b) for u,v,b in links]==[(set((u,v)),b) for u,v,b in job.checks]
    # Check the full affine fiber only in the compact controls.
    if n<=760:
        acquired = OrderedLinearReference(reader,{},data,tap)
        assert acquired.program==program
        assert acquired.shore.unit==job.ground_factor
        return acquired,reader,data,tap
    g,arms = shape(law.n,links,probe)
    assert g==program
    a,b = [LinearShore(law,old,links,probe,g,arms)
           for old in (law.shore,law.shore^((1<<law.n)-1))]
    assert a.active and not b.active and a.unit==job.ground_factor
    w = a.lift(g.default,rng)
    assert all(((w>>x)^(w>>y))&1==t for x,y,t in links)
    return a


def test():
    rng = Random(626)
    for no in (0,1):
        g = LinearMarker(folded(no),folded=True).program
        sampler,reader,rows,tap = model(g,31)
        assert sampler.fiber.lift_count==1<<19880
        if no:
            try:
                sampler.draw(rng)
            except ValueError as exc:
                assert "2-cycles" in str(exc)
            else:
                raise AssertionError("accepted a 4-cycle as a matching edge")
        else:
            assert sampler.shore.component.matrix==((3,),)
            assert sampler.shore.mass(exact_permanent)==573308928
            hist = Counter()
            for _ in range(6):
                result = original_bits(reader,sampler.draw(rng))
                assert all(result[u]^result[v]==t for (u,v),t in rows)
                hist[result[tap[0]]^result[tap[1]]] += 1
            assert set(hist)=={0,1}
            print("parallel ports",hist)
        z = LinearMarker(folded(no),folded=True,triads=True).program
        assert z.advances(3)
        assert model(z,32).component is None
        # One changed orientation on a service contact must break calibration.
        rows[20*30] = (rows[20*30][0],1-rows[20*30][1])
        try:
            OrderedLinearReference(reader,{},rows,tap)
        except ValueError:
            pass
        else:
            raise AssertionError("missed the single flipped contact")
    for size in (2,4,6):
        # Labelled parallel ports on a cyclic cubic matrix: two diagonal and one shifted.
        p = [None]*(6*size)
        for i in range(size):
            for j in range(3):
                a = 3*i+j
                b = 3*(size+(i+(j==2))%size)+j
                p[a],p[b] = b,a
        g = Program(tuple(p))
        assert g.advances(2)
        shore = model(g,33)
        assert shore.mass(exact_permanent)==(2**size+1)*shore.unit
        print("two colors",size,"matching count",2**size+1,"unit",shore.unit)
    print("three-color and changed-phase controls passed")


if __name__=="__main__":
    test()
