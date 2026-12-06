"""Replay independent-set energies on every logical state and on complete numbered native words."""

from collections import Counter
from fractions import Fraction
from itertools import product
from random import Random
from types import SimpleNamespace

import networkx as nx

from amplifying_a_reversible_program_on_buffered_named_sat_fibers import draw_at_frame
from canceling_unobserved_star_components_in_activity_polynomials import fundamental
from check_amplified_named_sat_words_from_reversible_preparations import literal_loss, preparation
from check_ordinary_buffered_fiber_on_received_sat_printers import errors_at
from hot_rows_and_cold_hard_equations_on_the_genuine_sat_restriction import COLD_CELL
from included_rows_at_one_common_sat_temperature import grid_weight
from ordinary_buffered_sat_fiber_from_received_row_errors import BufferedErrorTrellis
from planar_independent_sets_in_named_buffered_sat_reference_words import (
    independent_coefficients, independent_set_print, triangle_rich_cubic,
)
from planar_ordinary_sat_reference_with_separated_pinned_components import PlanarBufferedReference, planar_reference
from synthesizing_pauli_clause_updates import parity


def internal_edges(graph, word):
    return sum(((word>>u)&(word>>v))&1 for u,v in graph.edges())


def force_logical(case, field, logical, rng):
    bits = case.frame(field,rng)
    for v in case.graph:
        mask = case.masks[v]
        if parity(mask&bits)!=((logical>>v)&1)^case.offsets[v]:
            bits ^= mask&-mask
    assert case.logical(bits)==logical
    return bits


def counted(case, rng, *, all_fields):
    graph = case.graph
    n,edges = len(graph),len(graph.edges)
    a,r = case.coupling,case.repeats
    w = grid_weight(COLD_CELL)
    ranks,_ = fundamental([mask & ~case.fiber.pinned for mask,_ in case.fiber.records])
    assert len(ranks)==n and case.fiber.sites-case.fiber.pinned.bit_count()==30*n
    independent = [x for x in range(1<<n) if not internal_edges(graph,x)]
    best = max(x.bit_count() for x in independent)
    solves = [x for x in independent if x.bit_count()==best]
    winners = Counter()
    average = Fraction(0)
    fields = range(1<<n) if all_fields else (0,)
    for z in fields:
        loss = []
        for x in range(1<<n):
            named = force_logical(case,z,x,rng)
            measured = errors_at(case.fiber.records,named).bit_count()
            inside = internal_edges(graph,x)
            field_adjustment = sum((a*graph.degree(v)-1)*(1-2*((x>>v)&1)) for v in graph if (z>>v)&1)
            assert measured == n+r*(a*edges-x.bit_count()+2*a*inside+field_adjustment)
            assert case.fiber.imbalance(named)==0
            loss.append(measured)
        minimum = min(loss)
        sizes = {x.bit_count() for x,cost in enumerate(loss) if cost==minimum}
        winners[tuple(sorted(sizes))] += 1
        # Avoid cancellation when reading a very small exact tail.
        base = [w**(cost-minimum) for cost in loss]
        success = sum(base[x] for x in solves)/sum(base)
        if z==0:
            aligned = success
            aligned_partition = (1<<(29*n))*w**minimum*sum(base)
            assert aligned >= 1-(1<<n)*w**r
        average += success/len(fields)
    physical = PlanarBufferedReference(case.fiber,case.frame(0,rng),w)
    assert physical.partition==aligned_partition
    if 2*a>n:
        result = independent_coefficients(physical.partition,w,n,edges,a,r)
        assert result==tuple(sum(x.bit_count()==k for x in independent) for k in range(n+1))
    if a==1 and n==4 and nx.is_isomorphic(graph,nx.complete_graph(4)):
        assert winners=={(1,):5,(2,):6,(3,):5}
        assert abs(average-Fraction(5,16))<16*w**r
    return aligned,average,len(fields)*(1<<n)


def erased_distribution(case, rng):
    # Integrate three original pendant spins per vertex, holding its incident logical spin fixed.
    graph = case.graph
    n,r,a = len(graph),case.repeats,case.coupling
    w = grid_weight(COLD_CELL)
    constant = 1
    for v in graph:
        local = [sum(w**((a*graph.degree(v)-1)*r*(x^p)+(c^p)+(1^c^d)+(d^p))
                     for p,c,d in product(range(2),repeat=3)) for x in range(2)]
        assert local[0]==local[1]
        constant *= local[0]
    equal = [sum(((x>>u)&1)==((x>>v)&1) for u,v in graph.edges()) for x in range(1<<n)]
    masses = [w**(r*a*j) for j in equal]
    free = SimpleNamespace(sites=case.fiber.sites,pinned=0,records=case.fiber.records)
    reference = PlanarBufferedReference(free,0,w)
    assert reference.partition==(1<<(29*4*n))*constant*sum(masses)
    independent = [x for x in range(1<<n) if not internal_edges(graph,x)]
    best = max(x.bit_count() for x in independent)
    probability = sum(masses[x] for x in independent if x.bit_count()==best)/sum(masses)
    return probability,reference.draw(rng)


def checked_word(case,named):
    score,physical = case.native.complete(named)
    assert case.from_physical(physical)==named
    names = {abs(lit) for clause in case.native.printed for lit in clause}
    assert score==literal_loss(case.native.printed,physical,names)
    return score


def all_pin_patterns(case, rng):
    n = len(case.graph)
    actual = case.fiber.records
    base = errors_at(actual,force_logical(case,0,0,rng))
    def syndromes(masks):
        shifts = [0]
        for mask in masks:
            site = mask & -mask
            col = sum(int(bool(row&site))<<j for j,(row,_) in enumerate(actual))
            shifts.extend([x^col for x in shifts])
        return shifts
    logical = syndromes(case.masks[:n])
    pins = syndromes(case.masks[n:])
    for flags,shift in enumerate(pins):
        z = sum(((flags>>(3*v))&1)<<v for v in case.graph)
        tri = 0
        for v in case.graph:
            p,c,d = [(flags>>(3*v+j))&1 for j in range(3)]
            tri += (p^c)+(1^c^d)+(p^d)
        for x,syndrome in enumerate(logical):
            score = len(case.graph.edges)-x.bit_count()+2*internal_edges(case.graph,x)+2*z.bit_count()-4*(x&z).bit_count()
            assert (base^shift^syndrome).bit_count()==tri+case.repeats*score
    print("all independent pin parities and logical words on the numbered K4",len(pins)*len(logical),flush=True)


def numbered(graph, coupling, repeats, decorated, seed):
    case = independent_set_print(graph,decorated,coupling=coupling,repeats=repeats,seed=seed)
    rng = Random(seed+91)
    w = grid_weight(COLD_CELL)
    aligned,average,traces = counted(case,rng,all_fields=coupling==1)
    if coupling==1 and len(graph)==4:
        all_pin_patterns(case,rng)
    erased,unclamped = erased_distribution(case,rng)
    aligned_frame = case.frame(0,rng)
    fixed,receipt = draw_at_frame(case.fiber,aligned_frame,w,preparation(3,4,True)[0],planar_reference,rng)
    assert receipt.forward==1 and receipt.inverse==0
    x = case.logical(fixed)
    assert not internal_edges(case.graph,x)
    assert x.bit_count()==max(i.bit_count() for i in range(1<<len(graph)) if not internal_edges(graph,i))
    # A center flip leaves all logical groups fixed, and every returned exterior bit survives completion.
    assert case.logical(fixed^case.fiber.centers)==x
    scores = checked_word(case,fixed),checked_word(case,unclamped)
    print("vertices, coupling, repeats, printer, pivots, exact energies, prescribed/uniform/erased MIS probabilities, "
          "prescribed/erased losses, original clauses",len(graph),coupling,repeats,decorated,len(case.native.rows),
          traces,(float(aligned),float(average) if coupling==1 else None,float(erased)),
          scores,len(case.native.printed),flush=True)


def triangle_control():
    old = nx.complete_graph(4)
    rich,triangles = triangle_rich_cubic(old)
    assert nx.is_connected(rich) and nx.check_planarity(rich)[0] and set(dict(rich.degree).values())=={3}
    assert len({v for triangle in triangles for v in triangle})==3*len(triangles)
    assert all(all(rich.has_edge(triangle[i],triangle[(i+1)%3]) for i in range(3)) for triangle in triangles)
    # Check every unrestricted choice in the 12 new vertices of each substituted edge.
    local_scores = []
    for i,(u,v) in enumerate(old.edges):
        vertices = list(range(len(old)+12*i,len(old)+12*(i+1)))
        component = nx.relabel_nodes(rich.subgraph([u,v]+vertices),{w:j for j,w in enumerate(vertices+[u,v])})
        scores = []
        for ends in range(4):
            scores.append(max(b.bit_count() for b in range(1<<12)
                              if not internal_edges(component,b|(ends<<12))))
        assert scores==[5,5,5,4]
        local_scores.append(scores)
    extension = max(x.bit_count()+sum(local_scores[i][((x>>u)&1)+2*((x>>v)&1)] for i,(u,v) in enumerate(old.edges))
                    for x in range(1<<len(old)))
    assert extension==31
    ornament = ((0,1),(0,2),(1,3),(1,4),(2,3),(2,4),(3,4))
    for parent in (0,1):
        equal = [int((mask&1)==parent)+sum(((mask>>u)&1)==((mask>>v)&1) for u,v in ornament)
                 for mask in range(32)]
        winners = [mask for mask in range(32) if equal[mask]==min(equal)]
        assert min(equal)==1 and winners==([25] if parent==0 else [6])
        if parent==0:
            assert any((winners[0]>>u)&(winners[0]>>v)&1 for u,v in ornament)
    checks = 0
    for interior,outside in product(range(8),repeat=2):
        if interior.bit_count()>1:
            continue
        for v in range(3):
            if not (interior>>v)&1:
                touched = interior.bit_count()+((outside>>v)&1)
                assert -5+2*touched<=-1
                checks += 1
    print("connected hard-source extension control, vertices, disjoint triangles, alpha, projected rows, "
          "uniform high-field local improvements",len(rich),len(triangles),extension,6*4*(1<<12),checks,flush=True)


def bipartite_count():
    case = independent_set_print(nx.cubical_graph(),False,coupling=6,repeats=2,seed=31811)
    rng = Random(81559)
    w = grid_weight(COLD_CELL)
    obj = BufferedErrorTrellis(case.fiber,case.frame(0,rng),w,width_limit=8)
    data = independent_coefficients(obj.partition,w,8,12,6,2)
    assert data==(1,8,16,8,2,0,0,0,0)
    assert data==tuple(sum(x.bit_count()==k and not internal_edges(case.graph,x) for x in range(256))
                       for k in range(9))
    named = obj.draw(rng)
    print("cubic bipartite count, pivots, coefficients, fully scored native loss and rows",
          len(case.native.rows),data,checked_word(case,named),len(case.native.printed),flush=True)
    parallel = nx.MultiGraph()
    parallel.add_edges_from([(0,1)]*3)
    case = independent_set_print(parallel,True,coupling=2,repeats=3,seed=88200)
    obj = PlanarBufferedReference(case.fiber,case.frame(0,rng),w)
    assert independent_coefficients(obj.partition,w,2,3,2,3)==(1,2,0)
    print("three parallel old edges, pivots, true native score and clauses",len(case.native.rows),
          checked_word(case,obj.draw(rng)),len(case.native.printed),flush=True)


if __name__=="__main__":
    triangle_control()
    for decorated in (False,True):
        numbered(nx.complete_graph(4),1,5,decorated,117220+int(decorated))
        numbered(nx.complete_graph(4),4,5,decorated,217220+int(decorated))
    numbered(nx.circular_ladder_graph(3),1,7,False,317221)
    numbered(nx.path_graph(4),4,5,True,417222)
    bipartite_count()
