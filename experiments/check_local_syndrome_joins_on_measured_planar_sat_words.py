"""Exact local and inherited all-syndrome comparisons on the same measured cyclic SAT laws."""

from fractions import Fraction
from random import Random

import networkx as nx

from check_cyclic_interfaces_on_the_original_planar_sat_source import alternating_ring, disconnected_class
from check_joined_planar_sat_boundary_multiplicities import joined_diamonds, make_law, partial_field
from conditioned_cyclic_planar_sat_spin_words import MeasuredSpinMinima
from joining_cyclic_planar_sat_piece_interfaces import CyclicSpinLaw
from local_measurement_ranks_on_numbered_cyclic_sat_sources import LocalMeasuredMinima
from marked_energy_histograms_on_buffered_sat_spins import sector_histograms


def local_checks(graph, hot_cells):
    edges = [tuple(sorted(e)) for e in graph.edges()]
    rows = []
    for cell in hot_cells:
        # Two separate hot internal edges. Each of its two twin spins can be read physically.
        twins = []
        for key in ((4*cell,4*cell+2),(4*cell+2,4*cell+3)):
            edge = edges.index(key)
            first = len(graph)+12*edge
            twins.extend((first+3,first+4))
        rows.append(sum(1<<v for v in twins))
    return rows


def columns(rows, size):
    return tuple(sum(((row>>i)&1)<<j for j,row in enumerate(rows)) for i in range(size))


def test_affine(law, rows, *, marked=False):
    cols = columns(rows,law.N)
    rank = len(rows)
    dense = MeasuredSpinMinima(law,cols,rank).measure()
    hist = sector_histograms(law,cols,rank)[0] if marked else None
    for s in range(1<<rank):
        model = LocalMeasuredMinima(law,cols,s)
        ground = model.measure()[s]
        assert ground == dense[s]
        if hist is not None:
            assert ground == (min(hist[s]),hist[s][min(hist[s])])
            assert sum(hist[s].values()) == 1<<(law.N-rank)
        for seed in range(2):
            model.ground_word(s,*ground,Random(888+seed))
    print("global rank, maximum local rank, largest cut dimension, ports, products, entries",
          rank,max(model.local_ranks),max(model.cut_dimensions),model.port_solves,
          model.products_tested,model.retained_entries,flush=True)
    return model


def main():
    graph,field = alternating_ring(6)
    law = make_law(CyclicSpinLaw,graph,field,Fraction(1,256))
    a,b,c = local_checks(graph,(0,2,4))
    model = test_affine(law,(a^b,b^c,a^b^c))
    assert max(model.local_ranks) == 1 and max(model.cut_dimensions) == 0
    # All three original local bits equal one for displayed syndrome 100.
    model = LocalMeasuredMinima(law,columns((a^b,b^c,a^b^c),law.N),4)
    assert model.measure()[4][0] == law.floor+3
    # Whole measurements involving only port spins require no internal rank budget.
    port_rows = [3 << (4*cell) for cell in (0,2,4)]
    port = LocalMeasuredMinima(law,columns(port_rows,law.N),7)
    unrestricted = MeasuredSpinMinima(law,columns(port_rows,law.N),3)
    assert max(port.local_ranks) == 0 and port.measure()[7] == unrestricted.measure()[7]

    rng = Random(8925)
    for graph in (nx.MultiGraph([(0,1)]*3), disconnected_class()):
        field = rng.getrandbits(19*len(graph))
        law = make_law(CyclicSpinLaw,graph,field,Fraction(1,2))
        # For the disconnected cut class choose its decomposition at the same energy.
        if len(graph)>2:
            from joining_cyclic_planar_sat_piece_interfaces import PieceCactus
            from joining_planar_sat_ground_counts_at_received_cuts import cut_partitions
            parts = dict(cut_partitions(graph))["two-edge cuts"]
            law.join = PieceCactus(law,"two-edge cuts",parts)
            law.join.prepare()
            assert any(len(block.components)>1 for block in law.join.pieces)
        rows = tuple(rng.getrandbits(law.N) for _ in range(3))
        model = test_affine(law,rows,marked=len(graph)==2)
        assert max(model.local_ranks) == 3
        if len(graph)>2:
            assert max(model.cut_dimensions) == 3

    graph = joined_diamonds(3)
    law = make_law(CyclicSpinLaw,graph,partial_field(graph,set(range(4)),seam=37),Fraction(1,2))
    # Total rank controls every bit in a single component, but all exterior cut states have dimension zero.
    internal = law.join.internal[0][0]
    first = law.n+12*internal
    marks = [1<<(first+i) for i in range(8)]
    high = LocalMeasuredMinima(law,columns(marks,law.N),173)
    assert high.rank == max(high.local_ranks) == 8 and max(high.cut_dimensions) == 0
    floor,count = high.measure()[173]
    x = high.ground_word(173,floor,count,Random(546))
    assert (x>>first)&255 == 173
    print("one internal edge with eight private checks, global/local/outer, floor/count",
          high.rank,max(high.local_ranks),max(high.cut_dimensions),floor,count,flush=True)


if __name__ == "__main__":
    main()
