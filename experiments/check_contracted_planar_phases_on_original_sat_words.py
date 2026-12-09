"""Enumerate clean-chart overlaps, sample off the ground, and verify complete original words."""

from collections import Counter
from fractions import Fraction
from math import comb, isqrt
from random import Random

import networkx as nx

from check_amplified_named_sat_words_from_reversible_preparations import literal_loss
from check_few_field_draws_from_original_numbered_sat_stars import (
    forced_tail, histogram, physical_pins, registered_named_control, ring_grid, trellis_order,
)
from check_original_vertex_additions_on_two_error_planar_sat_frames import cubic_ladder
from check_original_vertices_after_uniform_planar_sat_buffer_sampling import local_prices
from contracting_clean_phases_in_buffered_planar_sat import (
    ContractedReference, ContractedSpinLaw, GroundChart, NumberedContractedSAT,
    fill_order, separator_order,
)
from hot_rows_and_cold_hard_equations_on_the_genuine_sat_restriction import COLD_CELL
from included_rows_at_one_common_sat_temperature import grid_weight
from ordinary_buffered_sat_fiber_from_received_row_errors import BufferedErrorTrellis
from planar_independent_sets_in_named_buffered_sat_reference_words import independent_set_print, triangle_rich_cubic
from recovering_field_faces_for_the_named_planar_sat_reference import FaceBufferedReference, minimum_field_cover, plane_faces


def spin_law(graph,field):
    n = len(graph)
    sites = tuple(range(19*n))
    return ContractedSpinLaw(graph,sites,tuple(graph.edges()),dict.fromkeys(sites,0),field,
                             grid_weight(COLD_CELL)**(38*n+31))


def all_chart_counts():
    graph,high = cubic_ladder(3)
    base = sum(1<<v for v in high)
    rng = Random(319333)
    checked = 0
    for field in (*range(64),base|(1<<6),base|(1<<18),1<<71,(1<<35)|(1<<60)):
        law = spin_law(graph,field)
        old = [(x,*law.old_price(x)) for x in range(64)]
        floor = min(e for x,e,w in old)
        counts = {x:w for x,e,w in old if e==floor}
        assert (law.floor,law.g)==(floor,sum(counts.values()))
        for group,chart in zip(law.groups,law.charts,strict=True):
            eligible = [(x,e,w) for x,e,w in old if all(((x>>u)^(x>>v))&1 for u,v in group)]
            local_floor = min(e for _,e,_ in eligible)
            assert chart.floor == local_floor
            assert chart.count == sum(w for _,e,w in eligible if e==local_floor)
            chosen = chart.draw_old(rng)
            assert any(x==chosen and e==local_floor for x,e,_ in eligible)
            checked += 1
        covered = sum(w*law.coverage(x) for x,w in counts.items())
        assert law.ground_envelope == covered
        assert all(law.coverage(x)>0 for x in counts)
        for x,w in counts.items():
            per_old = sum(Fraction(w,covered*law.coverage(x))
                          for group in law.groups if all(((x>>u)^(x>>v))&1 for u,v in group))
            assert per_old==Fraction(w,covered)
        assert law.energy(law.logical_draw(rng))==floor
        if field==base:
            factor = 3**graph.number_of_edges()
            assert sorted((w//factor,law.coverage(x)) for x,w in counts.items())==[(6,5),(6,5),(8,4)]
            variation = sum(abs(Fraction(w,law.g)-Fraction(w*law.coverage(x),covered))
                            for x,w in counts.items())/2
            assert variation == Fraction(6,115)
            assert law.energy(forced_tail(law))==floor+1
            print("three old words, true mass and chart envelope",law.g,covered,
                  "uncorrected TV",variation,"gap-one accepted",flush=True)
    print("parallel ladders, 68 field frames, independently checked charts",checked,flush=True)


def long_cylinder(height):
    graph = nx.Graph()
    for i in range(height+1):
        for j in range(6):
            graph.add_edge(6*i+j,6*i+(j+1)%6)
            if i<height and j%2==i%2:
                graph.add_edge(6*i+j,6*(i+1)+j)
    for i in (0,height):
        boundary = [6*i+j for j in range(6) if graph.degree(6*i+j)==2]
        v = len(graph)
        graph.add_edges_from((v,u) for u in boundary)
    return graph


def widths_and_growing_parameters():
    for graph,w in [(nx.path_graph(35),1),(nx.convert_node_labels_to_integers(nx.grid_2d_graph(2,17)),2)]:
        order = separator_order(graph,w)
        assert sorted(order) == sorted(graph)
        witnessed = fill_order(graph,order)[1]
        assert witnessed<=4*w+7
        print("constructive terminal separator",len(graph),w,witnessed,flush=True)
    cylinder = long_cylinder(24)
    law = spin_law(cylinder,3)
    assert law.budget==7 and len(law.groups)==7 and all(law.groups)
    assert sum(map(len,law.groups))==len(cylinder.edges())
    assert law.energy(law.logical_draw(Random(391733)))==law.floor
    # Compare with an unrestricted contraction on the same entire strip.
    direct = GroundChart(law,tuple(range(law.n)),law.width_bound)
    assert (law.floor,law.g)==(direct.floor,direct.count)
    print("plane face classes",law.n,[len(c) for c in law.groups],"widths",
          [c.width for c in law.charts],"uncontracted",direct.width,flush=True)
    for h in (1,2,3):
        graph = ring_grid(h)
        k = 2*(len(graph).bit_length()//2)
        high = (1 << k)-1  # disjoint old horizontal edges (0,1),(2,3),...
        assert all(graph.has_edge(i,i+1) for i in range(0,k,2))
        law = spin_law(graph,high)
        assert 3*law.deficit >= k
        candidates = 2*sum(comb(len(graph)-1,j) for j in range(min(3*law.deficit,len(graph)-1)+1))
        assert law.energy(law.logical_draw(Random(75330+h)))==law.floor
        print("growing-k grid",len(graph),k,law.deficit,"old tree words",candidates,
              "contraction widths",[c.width for c in law.charts],flush=True)


def numbered_overlap():
    graph,high = cubic_ladder(3)
    rich,_ = triangle_rich_cubic(graph)
    for decorated in (False,True):
        case = independent_set_print(rich,decorated,repeats=1,seed=80357+decorated)
        reader = NumberedContractedSAT(case.native.printed)
        frame = case.frame(sum(1<<v for v in high),Random(6391))
        pins = physical_pins(case,frame)
        # At this reduced repetition exercise the registered weight and the positive uniform branch.
        ref = reader.condition(reader.read_pins(pins))
        law = ref.spins
        assert (law.g,law.ground_envelope)==(20*3**9,92*3**9)
        codes = [law.ground_word(Random(6241)),forced_tail(law)]
        result = []
        for i,x in enumerate(codes):
            assert law.energy(x)==law.floor+i
            named = ref.lift(law.parities(x),Random(88651+i))
            loss,full = reader.native.complete(named)
            assert case.from_physical(full)==named and all(full[k]==bit for k,bit in pins.items())
            assert literal_loss(reader.native.printed,full,set(full))==loss
            result.append(loss)
        print("actual overlapping-chart packet",decorated,len(reader.fibers.records),
              len(reader.native.printed),result,flush=True)


def two_site_field_face_mass(law):
    """Sum the four cuts of the one-face, one-ghost residual triangle exactly."""
    assert law.n==2
    endpoint_tables = []
    for i,(u,v) in enumerate(law.ends):
        field = (law.field>>(2+12*i))&4095
        table = {}
        for s in (0,1):
            for t in (0,1):
                levels = Counter(local_prices(field,s,t))
                table[s,t] = sum(ways*law.q**cost for cost,ways in levels.items())
        endpoint_tables.append((u,v,table))
    masses = {}
    for s in (0,1):
        for t in (0,1):
            bits = (s,t)
            old = s+2*t
            mass = law.q**(-s-t-4*(old&law.field).bit_count())
            for u,v,table in endpoint_tables:
                mass *= table[bits[u],bits[v]]
            masses[s,t] = mass
    a,b,c,d = (masses[0,0],masses[0,1],masses[1,0],masses[1,1])
    left,right,edge = c*d/(a*b),b*d/(a*c),b*c/(a*d)
    residual = 0
    for cut in (1,left*edge,right*edge,left*right):
        squared = a*a*cut
        word = Fraction(isqrt(squared.numerator),isqrt(squared.denominator))
        assert word*word == squared
        residual += word
    return residual


def trellis_and_fields():
    graph = nx.MultiGraph([(0,1)]*3)
    rich,_ = triangle_rich_cubic(graph)
    case = independent_set_print(rich,False,repeats=4,seed=46093)
    reader = NumberedContractedSAT(case.native.printed)
    w = grid_weight(COLD_CELL)
    for high in (0,1,5):
        frame = case.frame(high,Random(83611))
        pins = physical_pins(case,frame)
        ref = reader.condition(reader.read_pins(pins))
        law = ref.spins
        distribution = histogram(law.n,law.ends,law.field)
        assert (law.floor,law.g)==(min(distribution),distribution[min(distribution)])
        full_mass = (1 << (29*law.N))*sum(count*w**(ref.loss_shift+ref.repeats*e)
                                           for e,count in distribution.items())
        trellis = BufferedErrorTrellis(reader.fibers,ref.fixed_word,w,order=trellis_order(ref),width_limit=9)
        assert trellis.partition==full_mass
        fine = min(Fraction(1,2),(1<<law.N)*law.q/(2*law.g))
        assert ref.relative_partition(fine)==full_mass
        face = FaceBufferedReference(reader.fibers,ref.fixed_word,w)
        covers = list(map(len,face.covers))
        assert sum(covers)>=6
        # Marginalizing all twelve interiors leaves two old sites on one face.
        assert len(minimum_field_cover(plane_faces(nx.Graph(graph)),set(graph)))==1
        assert ((1 << (29*law.N))*w**ref.loss_shift*two_site_field_face_mass(law)
                ==trellis.partition)
        print("same original rows",high,"field faces",covers,"residual old faces",1,
              "trellis width",max(trellis.trellis.widths),"absolute mass verified",flush=True)
    for orientation in (0,1):
        frame,(cost,word) = reader.draw_independent_frame(Fraction(1,19),Random(10971),
                                                          orientation=orientation)
        law = reader.condition(frame)
        assert (case.from_physical(word)^frame)&reader.fibers.pinned==0
        assert cost==literal_loss(reader.native.printed,word,set(word))
        print("exact iid frame and named draw",orientation,law.field.bit_count(),cost,flush=True)


if __name__=="__main__":
    all_chart_counts()
    widths_and_growing_parameters()
    numbered_overlap()
    trellis_and_fields()
    registered_named_control(ContractedReference)
