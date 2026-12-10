"""Many scrambled measured hot diamonds next to an unmeasured grid in a single cubic planar ring."""

from fractions import Fraction
from random import Random

import networkx as nx

from check_cyclic_interfaces_on_the_original_planar_sat_source import grid_cycle
from check_joined_planar_sat_boundary_multiplicities import make_law, partial_field
from check_local_syndrome_joins_on_measured_planar_sat_words import columns
from joining_cyclic_planar_sat_piece_interfaces import CyclicSpinLaw
from local_measurement_ranks_on_numbered_cyclic_sat_sources import LocalMeasuredMinima
from readout_frontier import basis_insert


def ring(height, diamonds):
    graph,_,size = grid_cycle(height,3)
    n = len(graph)
    u,v = next((u,v) for u,v in graph.edges() if {u//size,v//size} == {0,1})
    graph.remove_edge(u,v)
    last = u
    for i in range(diamonds):
        p = n+4*i
        graph.add_edges_from((p+a,p+b) for a,b in nx.complete_graph(4).edges() if (a,b)!=(0,1))
        graph.add_edge(last,p)
        last = p+1
    graph.add_edge(last,v)
    assert nx.check_planarity(graph)[0] and set(dict(graph.degree()).values())=={3}
    field = partial_field(graph,set(range(n,n+4*diamonds)),seam=37)
    edge_pos = {frozenset(pair):j for j,pair in enumerate(graph.edges())}
    rows = []
    for p in range(n,n+4*diamonds,4):
        row = 0
        for pair in ((p,p+2),(p+2,p+3)):
            first = len(graph)+12*edge_pos[frozenset(pair)]
            row |= (1<<(first+3)) | (1<<(first+4))
        rows.append(row)
    return graph,field,rows


def dense_basis(rows, targets, seed):
    n = len(rows)
    if len(targets) != n:
        raise ValueError("one observed target is required for each row")
    rng = Random(seed)
    directions, result, values = {}, [], []
    minimum_weight = 1 if n < 3 else max(2,n//3)
    while len(result) < n:
        mask = rng.getrandbits(n)
        if mask.bit_count() < minimum_weight or not basis_insert(directions,mask):
            continue
        row = value = 0
        for j in range(n):
            if mask>>j&1:
                row ^= rows[j]
                value ^= targets[j]
        result.append(row)
        values.append(value)
    return result,sum(bit<<i for i,bit in enumerate(values))


def demonstrate(height, diamonds):
    graph,field,local = ring(height,diamonds)
    law = make_law(CyclicSpinLaw,graph,field,Fraction(1,256))
    assert law.join.width==2 and law.price<=7
    old_price = law.floor
    cases = [(local,[1]*diamonds,diamonds,0),
             ([a^b for a,b in zip(local,local[1:])],[1]*(diamonds-1),diamonds//2,1)]
    for rows,targets,gap,expected_cut in cases:
        mixed,target = dense_basis(rows,targets,194613+height+len(rows))
        model = LocalMeasuredMinima(law,columns(mixed,law.N),target)
        floor,count = model.measure()[target]
        assert max(model.local_ranks)==1 and max(model.cut_dimensions)==expected_cut
        assert floor==old_price+gap
        x=model.ground_word(target,floor,count,Random(201467))
        assert all((x&row).bit_count()%2==bit for row,bit in zip(rows,targets,strict=True))
        print("grid height, old sites, rich sites, measured rank, local/cut, local price,"
              " floor gap, count bits, port solves/products/entries",height,law.n,law.N,model.rank,
              max(model.local_ranks),expected_cut,law.price,gap,count.bit_length(),
              model.port_solves,model.products_tested,model.retained_entries,flush=True)


if __name__=="__main__":
    demonstrate(1,8)
    demonstrate(2,20)
