"""Measure boundary dimensions of original prism factors with parity pairs at arbitrary distances."""

from fractions import Fraction
from random import Random

import networkx as nx

from binary_features_in_the_measured_planar_sat_reference import BinaryFeatureMinima
from check_extensive_scrambled_parities_on_a_cubic_planar_grid_ring import dense_basis
from check_joined_planar_sat_boundary_multiplicities import make_law
from check_local_syndrome_joins_on_measured_planar_sat_words import columns
from check_original_vertices_after_uniform_planar_sat_buffer_sampling import local_prices
from few_field_draws_from_numbered_ornamented_sat_stars import OrdinarySpinLaw


def balanced_cuts(side, pairs):
    """Every binary edge-factor tree has a cut with between one and two thirds of the rungs."""
    floor = side+1
    checked = 0
    for mask in range(1 << (side-1)):
        if not side <= 3*mask.bit_count() <= 2*side:
            continue
        rotation = ((mask << 1) & ((1 << side)-1)) | (mask >> (side-1))
        crossing_cycle = (rotation^mask).bit_count()
        crossing_syndrome = sum(((mask >> a) ^ (mask >> b)) & 1 for a,b in pairs)
        floor = min(floor, crossing_cycle+crossing_syndrome)
        checked += 1
    return floor, checked


def strip_profile(side, pairs):
    left = set()
    all_edges = set()
    schedule = []
    for i in range(side):
        j = (i+1)%side
        steps = [tuple(sorted((i,j))), tuple(sorted((side+i,side+j))), (i,side+i)]
        schedule.extend(steps)
        all_edges.update(steps)
    seen = set()
    profile = []
    for edge in schedule:
        left.add(edge)
        if edge[1]-edge[0] == side:
            seen.add(edge[0])
        shared = set(v for e in left for v in e) & set(v for e in all_edges-left for v in e)
        syndrome = sum((a in seen) != (b in seen) for a,b in pairs)
        profile.append((len(shared),syndrome))
    return max(x+y for x,y in profile), max(y for _,y in profile)


def growing(side):
    graph = nx.circular_ladder_graph(side)
    law = make_law(OrdinarySpinLaw, graph, 0, Fraction(1,256))
    edge_id = {frozenset(edge): j for j,edge in enumerate(law.ends)}
    rungs = [edge_id[frozenset((i,side+i))] for i in range(side)]
    order = list(range(side))
    Random(81139+side).shuffle(order)
    pairs = list(zip(order[::2],order[1::2],strict=True))
    def feature(i):
        return 24 << (law.n+12*rungs[i])
    rows = [feature(i)^feature(j) for i,j in pairs]
    mixed, target = dense_basis(rows,[1]*len(rows),18317+side)
    model = BinaryFeatureMinima(law,columns(mixed,law.N),target)
    minimum, ways = model.measure()[target]
    assert minimum-law.floor == side//2 and len(model.groups) == side//2
    word = model.ground_word(target,minimum,ways,Random(41845))
    assert law.energy(word) == minimum
    assert all((row&word).bit_count()%2 for row in rows)
    neighbor = list(zip(range(0,side,2),range(1,side,2),strict=True))
    nearby = strip_profile(side,neighbor)
    assert nearby[0] <= 7 and nearby[1] == 1
    wide = strip_profile(side,pairs)
    cut = balanced_cuts(side,pairs) if side<=20 else None
    if cut is not None:
        assert 2 <= cut[0] <= wide[0]
    print("prism side, logical sites, dense rank, floor gap/count bits, long and adjacent strip "
          "(old+syndrome, syndrome), minimum balanced crossing and cuts checked",
          side,law.N,len(rows),minimum-law.floor,ways.bit_length(),wide,nearby,cut,flush=True)


def joint_feature_control():
    results = []
    for a,b in ((0,0),(0,1),(1,0),(1,1)):
        sections = [[],[],[],[]]
        for word,energy in enumerate(local_prices(0,a,b)):
            y = ((word >> 3) ^ (word >> 4)) & 1
            z = ((word >> 2) ^ (word >> 7)) & 1
            sections[2*y+z].append(energy)
        results.append(tuple((min(section),section.count(min(section))) for section in sections))
    assert results[1] == ((-5,1),(-5,2),(-4,2),(-4,4))
    assert results[2] == ((-5,1),(-5,2),(-4,2),(-3,6))
    print("joint weighted/root features on a single edge, endpoint sectors and actual minima",results)


if __name__ == "__main__":
    joint_feature_control()
    for side in (12,16,20,48,128):
        growing(side)
