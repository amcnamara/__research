"""Exact sector weights, weighted dual cuts and native nonground trials on nonbipartite hosts."""

from collections import Counter
from fractions import Fraction
from itertools import product
from random import Random

import networkx as nx

from check_amplified_named_sat_words_from_reversible_preparations import literal_loss
from check_few_field_draws_from_original_numbered_sat_stars import forced_tail, histogram, physical_pins, ring_grid
from check_independent_field_errors_on_original_planar_sat_vertices import registered_inventory, registered_literal_replay
from check_ordinary_buffered_fiber_on_received_sat_printers import errors_at
from check_original_vertices_after_uniform_planar_sat_buffer_sampling import local_prices
from contracting_clean_phases_in_buffered_planar_sat import ContractedReference, GroundChart, fill_order
from contracting_clean_phases_in_buffered_planar_sat import ContractedSpinLaw
from few_field_draws_from_numbered_ornamented_sat_stars import OrdinarySpinLaw
from hot_rows_and_cold_hard_equations_on_the_genuine_sat_restriction import COLD_CELL
from included_rows_at_one_common_sat_temperature import grid_weight
from ordinary_sat_words_near_a_maximum_planar_cut import (
    EndpointReference, EndpointSpinLaw, NearCutReference, NearCutSpinLaw,
    NumberedEndpointSAT, NumberedNearCutSAT, weighted_plane_cut,
)
from planar_independent_sets_in_named_buffered_sat_reference_words import independent_set_print, triangle_rich_cubic
from two_fixed_quantum_programs_on_named_sat_site_neighborhoods import BufferedSitePrograms


def make_law(cls,graph,field,q):
    nodes = tuple(range(19*len(graph)))
    return cls(graph,nodes,tuple(graph.edges()),dict.fromkeys(nodes,0),field,q)


def doubled_path():
    host = nx.MultiGraph(nx.complete_graph(4))
    host.remove_edge(0,1)
    host.add_edges_from(((0,4),(4,5),(4,5),(5,1)))
    return host


def endpoint_mis(graph,shore,bad):
    """The granted old-vertex baseline: guess endpoints, then apply bipartite vertex cover."""
    fixed = tuple(sorted({u for u,_ in bad}))
    result = set()
    for choice in range(1<<len(fixed)):
        chosen = {v for i,v in enumerate(fixed) if (choice>>i)&1}
        if graph.subgraph(chosen).number_of_edges():
            continue
        forbidden = set(fixed)|{u for v in chosen for u in graph[v]}
        free = nx.Graph(graph.subgraph(set(graph)-forbidden))
        left = {v for v in free if (shore>>v)&1}
        matched = nx.bipartite.maximum_matching(free,top_nodes=left)
        cover = nx.bipartite.to_vertex_cover(free,matched,top_nodes=left)
        candidate = chosen|(set(free)-cover)
        if len(candidate)>len(result):
            result = candidate
    assert not graph.subgraph(result).number_of_edges()
    return result


def dual_cut_checks():
    total = 0
    for g in nx.graph_atlas_g():
        if not 2<=len(g)<=6 or not nx.is_connected(g) or not nx.check_planarity(g)[0]:
            continue
        for weighted in (False,True):
            h = nx.MultiGraph()
            for u,v in g.edges():
                h.add_edges_from([(u,v)]*(1+(2*u+v)%3 if weighted else 1))
            sh,bad,value,good = weighted_plane_cut(h)
            best = min(sum(not (((x>>u)^(x>>v))&1) for u,v in h.edges()) for x in range(1<<len(h)))
            assert value==best and nx.is_connected(good)
            assert set(bad)=={tuple(sorted((u,v))) for u,v in h.edges() if not (((sh>>u)^(sh>>v))&1)}
            total += 1
    g = doubled_path()
    wrong = 3  # old vertices 0 and 1 on one shore; both path interiors on the other.
    cost = lambda h: sum(not (((wrong>>a)^(wrong>>b))&1) for a,b in h.edges())
    assert weighted_plane_cut(g)[2]==weighted_plane_cut(nx.Graph(g))[2]==2
    assert (cost(nx.Graph(g)),cost(g))==(2,3)
    print("dual versus every coloring",total,"parallel-support tie costs 2 vs 3",flush=True)


def old_temperature_weights(law):
    tables = []
    for i in range(len(law.ends)):
        field = (law.field>>(law.n+12*i))&4095
        local = []
        for s,t in product((0,1),repeat=2):
            levels = Counter(local_prices(field,s,t))
            local.append(sum(m*law.q**e for e,m in levels.items()))
        tables.append(local)
    weights = []
    for x in range(1<<law.n):
        mass = law.q**(-x.bit_count()-4*(x&law.field).bit_count()-law.floor)
        for (u,v),table in zip(law.ends,tables,strict=True):
            mass *= table[2*((x>>u)&1)+((x>>v)&1)]
        weights.append(mass)
    return weights


def section_ground(section,law,rng):
    while True:
        word = section.ground_trial(law,rng)
        if word is not None:
            return word


class ReraceTape:
    def __init__(self,menu,indices,words):
        self.menu = menu
        self.indices = iter(indices)
        self.words = iter(words)
        self.seen = []

    def randrange(self,total):
        if total==self.menu.total:
            i = next(self.indices)
            self.seen.append(i)
            return sum(self.menu.tickets[:i])
        section = self.menu.sections[self.seen[-1]]
        q = self.menu.law.q
        ground = section.envelope*q.denominator
        if total==ground+(1<<self.menu.free)*q.numerator:
            return ground
        return 0

    def getrandbits(self,n):
        assert n==self.menu.law.N
        return next(self.words)


def forced_sector_restart(law):
    menu = law.conditioned
    low = min(range(len(menu.sections)),key=lambda i:menu.sections[i].floor)
    high = max(range(len(menu.sections)),key=lambda i:(menu.sections[i].floor,i!=low))
    assert low!=high
    rng = Random(153877)
    first = section_ground(menu.sections[low],law,rng)
    ground = section_ground(menu.sections[high],law,rng)
    candidates = [ground^(1<<v) for v in range(law.N) if not (menu.mask>>v)&1]
    tail = min((x for x in candidates if law.energy(x)>menu.sections[high].floor),key=law.energy)
    tape = ReraceTape(menu,(low,high),(first,tail))
    assert law.logical_draw(tape)==tail and tape.seen==[low,high]
    assert law.energy(tail)>law.floor and tail&menu.mask==menu.sections[high].bits
    return tail


def all_sector_masses():
    q = grid_weight(COLD_CELL)
    tested = 0
    for graph in (nx.complete_graph(4),doubled_path(),nx.circular_ladder_graph(3)):
        root = weighted_plane_cut(graph)[1][0][0]
        for field in (0,1<<root,1<<(len(graph)+2),(1<<root)|(1<<(len(graph)+13))):
            direct = make_law(NearCutSpinLaw,graph,field,q)
            by_pins = make_law(EndpointSpinLaw,graph,field,q)
            menu = by_pins.conditioned
            assert (direct.floor,direct.g)==(by_pins.floor,by_pins.g)
            old = [(x,*direct.old_price(x)) for x in range(1<<direct.n)]
            best = min(e for _,e,_ in old)
            assert best==direct.floor and sum(w for _,e,w in old if e==best)==direct.g
            masses = old_temperature_weights(direct)
            # Check the full law using a separate literal energy histogram on K4.
            if direct.n==4:
                true = histogram(direct.n,direct.ends,direct.field)
                assert sum(masses)==sum(w*q**(e-best) for e,w in true.items())
            global_envelopes = []
            target = []
            sector_census = []
            for section in menu.sections:
                words = [(x,e,w) for x,e,w in old if x&menu.mask==section.bits]
                floor = min(e for _,e,_ in words)
                g = sum(w for _,e,w in words if e==floor)
                assert (section.floor,section.ground_count(direct,menu.endpoints))==(floor,g)
                sector_census.append((floor, g, section.envelope))
                envelope = (section.envelope+(1<<menu.free)*q)*q**(floor-best)
                mass = sum(masses[x] for x,_,_ in words)
                assert 0 < mass <= envelope
                global_envelopes.append(envelope)
                target.append(mass)
                tested += 1
            assert all(Fraction(t,menu.total)==v/sum(global_envelopes)
                       for t,v in zip(menu.tickets,global_envelopes,strict=True))
            accepted = [Fraction(t,menu.total)*z/u for t,z,u
                        in zip(menu.tickets,target,global_envelopes,strict=True)]
            assert [v/sum(accepted) for v in accepted]==[z/sum(masses) for z in target]
            if graph.number_of_nodes()==4 and field==1<<root:
                assert (best,direct.g)==(-35,18954)
                assert sorted((floor, g) for floor, g, _ in sector_census)==[
                    (-35,4374),(-35,14580),(-31,14580),(-31,16038)]
                tv = sum(abs(z/sum(target)-Fraction(1,4)) for z in target)/2
                assert tv > Fraction(49,100)
                direct_trials = (direct.ground_envelope+(1<<direct.N)*q)/sum(target)
                section_trials = sum(global_envelopes)/sum(target)
                assert 127*10**14<direct_trials<128*10**14
                assert 636*10**13<section_trials<637*10**13
                print("K4 one-field sectors (floor, distinct grounds, ground envelope)", sector_census,
                      "uniform-sector TV",float(tv),"two actual mean trials",float(direct_trials),
                      float(section_trials),"tail gap",direct.energy(forced_sector_restart(by_pins))-best,
                      flush=True)
            if graph.number_of_nodes()==4 and not field:
                assert direct.g==49572
                pair = sum(w for x,e,w in old if e==best and x.bit_count()==2)
                assert Fraction(pair,direct.g)==Fraction(9,17)
                assert len(endpoint_mis(graph,direct.shore,direct.bad))==1
                assert fill_order(nx.Graph(graph))[1]==3
                uncontracted = GroundChart(direct,tuple(range(4)),3)
                assert (uncontracted.floor,uncontracted.count)==(best,direct.g)
    print("every exact endpoint sector and full rejection law",tested,flush=True)


def different_parallel_tables():
    graph = doubled_path()
    copies = [i for i,e in enumerate(graph.edges()) if tuple(sorted(e))==(4,5)]
    assert len(copies)==2
    errors = [1<<(len(graph)+12*i+2) for i in copies]
    q = grid_weight(COLD_CELL)
    laws = [make_law(NearCutSpinLaw,graph,field,q) for field in (errors[0],sum(errors))]
    assert [(law.floor,law.g) for law in laws]==[(-51,682344),(-55,437400)]
    weights = [old_temperature_weights(law) for law in laws]
    first,second = [[w/sum(masses) for w in masses] for masses in weights]
    tv = sum(abs(a-b) for a,b in zip(first,second,strict=True))/2
    assert Fraction(53,1000)<tv<Fraction(54,1000)
    one = make_law(EndpointSpinLaw,graph,errors[0],q)
    assert (one.floor,one.g)==(laws[0].floor,laws[0].g)
    print("one changed parallel interior, erroneous duplicated table TV",float(tv),flush=True)
    even = nx.MultiGraph([(0,1)]*3)
    for field in (0,1,5):
        results = [make_law(cls,even,field,q) for cls in
                   (OrdinarySpinLaw,ContractedSpinLaw,NearCutSpinLaw,EndpointSpinLaw)]
        assert len({(s.floor,s.g) for s in results})==1
    print("earlier tree/contracted and both new receivers agree on all three even frames",flush=True)


def triangular_grid(h,cells):
    original = ring_grid(h)
    graph = original.copy()
    # Choose separated old sites by the received vertex order for this printed family.
    marked = []
    for v in sorted(original):
        if all(v not in original[w] for w in marked):
            marked.append(v)
        if len(marked)==cells:
            break
    assert len(marked)==cells
    for v in marked:
        a,b,c = sorted(graph[v])
        i = max(graph)+1
        graph.remove_edges_from(((v,b),(v,c)))
        graph.add_edges_from(((v,i),(i,i+1),(i+1,v),(i,b),(i+1,c)))
    assert nx.check_planarity(graph)[0] and set(dict(graph.degree).values())=={3}
    return graph


def growing_defects():
    for h,j in ((1,2),(2,3),(3,4)):
        graph = triangular_grid(h,j)
        k = j
        field = (1<<k)-1
        law = make_law(NearCutSpinLaw,graph,field,Fraction(1,2**(38*len(graph)+31)))
        assert j<=law.uncut<=2*j
        assert law.energy(law.logical_draw(Random(35391+h)))==law.floor
        print("triangular grid h, old vertices, disjoint odd faces, b,k, direct widths",h,
              len(graph),j,law.uncut,k,[c.width for c in law.charts],flush=True)


def numbered_odd_cases():
    old = nx.complete_graph(4)
    rich,_ = triangle_rich_cubic(old)
    for decorated in (False,True):
        case = independent_set_print(rich,decorated,repeats=1,seed=35191+decorated)
        reader = NumberedNearCutSAT(case.native.printed)
        frame = case.frame(1,Random(51971))
        pins = physical_pins(case,frame)
        fixed = reader.read_pins(pins)
        try:
            ContractedReference(reader.fibers,fixed,grid_weight(COLD_CELL))
        except ValueError as exc:
            assert "bipartite" in str(exc)
        else:
            raise AssertionError("the old bipartite-only entry accepted K4")
        ref = reader.condition(fixed)
        endpoint_reader = NumberedEndpointSAT(case.native.printed)
        other = endpoint_reader.condition(endpoint_reader.read_pins(pins))
        assert ref.field.bit_count()==1 and ref.spins.g==other.spins.g==18954
        ground_loss = ref.loss_shift + ref.repeats * ref.spins.floor
        observed_mass = (
            (1 << (29 * ref.spins.N)) * ref.weight**ground_loss
            * sum(old_temperature_weights(ref.spins))
        )
        for sampler in (ref, other):
            assert sampler.relative_partition(Fraction(1, 100)) == observed_mass
        words = [ref.spins.ground_word(Random(19731)),forced_tail(ref.spins),
                 forced_sector_restart(other.spins)]
        costs = []
        for i,x in enumerate(words):
            named = ref.lift(ref.spins.parities(x),Random(57731+i))
            loss,full = reader.native.complete(named)
            assert case.from_physical(full)==named and all(full[v]==bit for v,bit in pins.items())
            assert literal_loss(reader.native.printed,full,set(full))==loss
            costs.append((ref.spins.energy(x)-ref.spins.floor,loss))
        complement = case.frame(((1<<len(rich))-1)^1,Random(51971))
        twin = reader.condition(reader.read_pins(physical_pins(case,complement)))
        assert twin.field==ref.field and twin.spins.g==ref.spins.g
        assert all(twin.gauge[v]^ref.gauge[v] for v in ref.gauge)
        clean_pins = physical_pins(case,case.frame(0,Random(61931)))
        clean = reader.condition(reader.read_pins(clean_pins))
        named = clean.draw_ground(Random(3860))
        extracted = clean.independent_old_sites(named)
        assert len(extracted)==len(endpoint_mis(clean.old,clean.spins.shore,clean.spins.bad))==1
        old_cost,old_word = reader.native.complete(named)
        assert literal_loss(reader.native.printed,old_word,set(old_word))==old_cost
        print("clause-only odd receiver",decorated,len(reader.fibers.records),len(reader.native.printed),
              "gap and actual costs",costs,"clean original MIS",sorted(extracted),old_cost,flush=True)


def registered_control():
    old = nx.complete_graph(4)
    rich,_ = triangle_rich_cubic(old)
    n = len(rich)
    blocks,factors = registered_inventory(rich)
    masks = [sum(1<<(i-1) for i in block) for block in blocks]
    rows = [(masks[u]|masks[v],t) for u,v,t,m in factors for _ in range(m)]
    fibers = BufferedSitePrograms(rows,120*n,n)
    field = 1
    frame = Random(67371).getrandbits(120*n)
    for j in range(3*n):
        mask = masks[n+j]
        if ((frame&mask).bit_count()&1)!=((field>>(j//3))&1):
            frame ^= mask&-mask
    w = grid_weight(COLD_CELL)
    direct = NearCutReference(fibers,frame,w)
    endpoint = EndpointReference(fibers,frame,w)
    assert direct.spins.uncut==endpoint.spins.uncut==2
    first = direct.draw(Random(92837))
    second = endpoint.draw(Random(747927))
    rare = forced_sector_restart(endpoint.spins)
    third = endpoint.lift(endpoint.spins.parities(rare),Random(87173))
    for label,named in (("direct",first),("endpoint",second),("reraced-tail",third)):
        assert named&fibers.pinned==frame&fibers.pinned
        logical = sum(((named&mask).bit_count()&1)<<i for i,mask in enumerate(masks[:n]))
        print("registered K4",label,hex(logical),flush=True)
        registered_literal_replay(rich,field,logical,original_vertices=4,named_exterior=named)
    for orientation in (0, 1):
        observed, errors = direct.balanced_frame(Fraction(2, n), Random(53624), orientation=orientation)
        conditional = NearCutReference(fibers, observed, w)
        law = conditional.spins
        named = conditional.draw(Random(27791))
        logical_word = 0
        for i, v in enumerate(conditional.nodes):
            parity = (conditional.bundles[v] & named).bit_count() & 1
            logical_word |= (parity ^ conditional.gauge[v]) << i
        row_loss = errors_at(rows, named).bit_count()
        assert (named & fibers.pinned) == (observed & fibers.pinned)
        assert law.field.bit_count() == errors
        assert row_loss == conditional.loss_shift + conditional.repeats * law.energy(logical_word)
        ground_loss = conditional.loss_shift + conditional.repeats * law.floor
        ground_mass = (1 << (29 * n)) * w**ground_loss * law.g
        assert conditional.relative_partition(Fraction(1, 100)) == ground_mass
        print("fresh registered odd iid frame", orientation, errors, "actual signed loss", row_loss, flush=True)


if __name__=="__main__":
    dual_cut_checks()
    all_sector_masses()
    different_parallel_tables()
    growing_defects()
    numbered_odd_cases()
    registered_control()
