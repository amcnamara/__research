"""Independent energy histograms, forced positive-temperature atoms and the original named files."""

from collections import Counter
from fractions import Fraction
from itertools import product
from random import Random

import networkx as nx

from check_amplified_named_sat_words_from_reversible_preparations import literal_loss
from check_independent_field_errors_on_original_planar_sat_vertices import registered_inventory, registered_literal_replay
from check_ordinary_buffered_fiber_on_received_sat_printers import errors_at
from check_original_vertices_after_uniform_planar_sat_buffer_sampling import ENDS, local_prices
from few_field_draws_from_numbered_ornamented_sat_stars import (
    FewFieldReference, NumberedFewFieldSAT, OrdinarySpinLaw, acquire_ornaments,
)
from hot_rows_and_cold_hard_equations_on_the_genuine_sat_restriction import COLD_CELL
from included_rows_at_one_common_sat_temperature import grid_weight
from ordinary_buffered_sat_fiber_from_received_row_errors import BufferedErrorTrellis
from planar_independent_sets_in_named_buffered_sat_reference_words import independent_set_print, triangle_rich_cubic
from recovering_field_faces_for_the_named_planar_sat_reference import FaceBufferedReference, plane_faces
from two_fixed_quantum_programs_on_named_sat_site_neighborhoods import BufferedSitePrograms


def histogram(n,ends,field):
    local = [[Counter(local_prices((field>>(n+12*i))&4095,s,t)) for s,t in ENDS]
             for i in range(len(ends))]
    total = Counter()
    for old in range(1<<n):
        dist = Counter({-old.bit_count()-4*(old&field).bit_count():1})
        for (u,v),table in zip(ends,local,strict=True):
            out = Counter()
            entry = table[2*((old>>u)&1)+((old>>v)&1)]
            for previous,count in dist.items():
                for e,ways in entry.items():
                    out[previous+e] += count*ways
            dist = out
        total.update(dist)
    assert sum(total.values()) == 1 << (n+12*len(ends))
    return total


class ForceUniformSpin:
    """Witness the actual uniform proposal, including retry on an already-ground proposal."""
    def __init__(self,law,proposals):
        self.law = law
        self.proposals = iter(proposals)
        self.uniform_draws = 0
        self.bounds = []

    def randrange(self,upper):
        self.bounds.append(upper)
        ground = self.law.ground_envelope*self.law.q.denominator
        if upper == ground+(1 << self.law.N)*self.law.q.numerator:
            return ground
        return 0

    def getrandbits(self,n):
        assert n == self.law.N
        self.uniform_draws += 1
        return next(self.proposals)


def forced_tail(law):
    ground = law.ground_word(Random(315))
    assert law.energy(ground) == law.floor
    candidates = [ground^(1<<i) for i in range(law.N)]
    x = min((x for x in candidates if law.energy(x)>law.floor),key=law.energy)
    gap = law.energy(x)-law.floor
    tape = ForceUniformSpin(law,[ground,x])
    assert law.logical_draw(tape) == x and tape.uniform_draws == 2
    assert tape.bounds[-1] == law.q.denominator**(gap-1)
    # Per named logical atom before retry-normalization, the omitted common
    # divisor is the ground envelope plus 2^N q.
    assert law.q * law.q**(gap-1) == law.q**gap
    return x


def physical_pins(case,frame):
    answer = {}
    for i,v in enumerate(case.native.sites):
        if (case.fiber.pinned>>i)&1:
            name = case.native.mapping[v]
            answer[abs(name)] = 1^((frame>>i)&1)^int(name<0)
    return answer


def trellis_order(ref):
    law = ref.spins
    sites = []
    for i in range(len(law.ends)):
        start = law.n+12*i
        sites.extend(start+j for j in (2,3,4,5,6,0,7,8,9,10,11,1))
    sites.extend(range(law.n))
    rank = {law.nodes[v]:i for i,v in enumerate(sites)}
    def key(i):
        group,h = ref.signed_scopes[i]
        free = tuple(sorted(rank[v] for v in group if v in rank))
        return ((free[0] if free else -1),free,h)
    return sorted(range(ref.rows),key=key)


def recovered_controls():
    original = nx.MultiGraph([(0,1)]*3)
    rich,_ = triangle_rich_cubic(original)
    w = grid_weight(COLD_CELL)
    for decorated in (False,True):
        case = independent_set_print(rich,decorated,repeats=8,seed=93085+decorated)
        reader = NumberedFewFieldSAT(case.native.printed)
        assert reader.fibers.pinned == case.fiber.pinned
        template = reader.condition(0)
        seed0,count0 = template.balanced_frame(0,Random(14863))
        seed1,count1 = template.balanced_frame(0,Random(14863),orientation=1)
        assert count0==count1==0 and case.fiber.imbalance(seed0)==case.fiber.imbalance(seed1)==0
        assert all(((mask&(seed0^seed1)).bit_count()&1)==1 for mask in case.masks[38:])
        noisy,k = template.balanced_frame(Fraction(1,8),Random(31729))
        assert 0 < k < 19 and reader.condition(noisy).field.bit_count()==k
        for eta,cap in ((0,0),(1,0)):
            observed,(loss,word) = reader.draw_independent_frame(eta,Random(31681),max_errors=cap)
            assert (case.from_physical(word)^observed)&case.fiber.pinned == 0
            assert loss == literal_loss(reader.native.printed,word,set(word))
        for z in (0,1,3,5,1<<13,5^((1<<38)-1)):
            frame = case.frame(z,Random(9391))
            pins = physical_pins(case,frame)
            recovered = reader.read_pins(pins)
            assert recovered == frame & case.fiber.pinned
            ref = reader.condition(recovered)
            law = ref.spins
            assert law.n==2 and law.N==38 and law.field.bit_count()==min(z.bit_count(),38-z.bit_count())
            levels = histogram(law.n,law.ends,law.field)
            floor = min(levels)
            assert (floor,levels[floor]) == (law.floor,law.g)
            real = sum(count*law.q**(e-floor) for e,count in levels.items())
            ground_tv = (real-law.g)/real
            assert 0 < ground_tv <= (1<<38)*law.q/law.g
            fine = (1 << 38)*law.q/(2*law.g)
            prefactor = (1 << (29*38))*w**(ref.loss_shift+ref.repeats*floor)
            assert ref.relative_partition(fine) == prefactor*real
            assert ref.relative_partition(Fraction(1,100)) == prefactor*law.g
            if not decorated and z in (0,1,5):
                trellis = BufferedErrorTrellis(reader.fibers,recovered,w,order=trellis_order(ref),width_limit=9)
                assert trellis.partition == prefactor*real
                print("same-frame exact trellis",hex(z),max(trellis.trellis.widths),flush=True)
            if z == 5:
                try:
                    FaceBufferedReference(reader.fibers,recovered,w,face_limit=5)
                except ValueError as exc:
                    assert "minimum field cover" in str(exc)
                else:
                    raise AssertionError("six separate ornaments fitted within five field faces")
            tail = forced_tail(law)
            modes = [("exact",ref.draw(Random(6831))),("ground",ref.draw_ground(Random(84431))),
                     ("tail",ref.lift(law.parities(tail),Random(28311)))]
            measured = []
            for category,named in modes:
                assert named & reader.fibers.pinned == recovered
                inferred = sum((((ref.bundles[v]&named).bit_count()&1)^law.offsets[v])<<i
                               for i,v in enumerate(law.nodes))
                cost = errors_at(reader.fibers.records,named).bit_count()
                assert cost == ref.loss_shift+ref.repeats*law.energy(inferred)
                if category=="tail":
                    assert inferred==tail and law.energy(inferred)>floor
                native_cost,word = reader.native.complete(named)
                assert case.from_physical(word) == named
                assert all(word[v]==bit for v,bit in pins.items())
                assert native_cost == literal_loss(reader.native.printed,word,set(word))
                measured.append((category,cost,native_cost))
            print("received",decorated,hex(z),"ground count",law.g,"tree words",law.examined,
                  "true ground-only TV",float(ground_tv),"native",measured,flush=True)
        # A malformed signed pair invalidates the printed gauge.
        records = list(reader.fibers.records)
        records[0] = records[0][0],records[0][1]^1
        try:
            FewFieldReference(BufferedSitePrograms(records,reader.fibers.sites,38),0,w)
        except ValueError:
            pass
        else:
            raise AssertionError("opposed duplicate signs survived acquisition")


def ring_grid(h):
    graph = nx.Graph()
    m = 6*h
    for i in range(h+1):
        for j in range(m):
            graph.add_edge(i*m+j,i*m+(j+1)%m)
            if i<h and j%2==i%2:
                graph.add_edge(i*m+j,(i+1)*m+j)
    for i in (0,h):
        boundary = [i*m+j for j in range(m) if graph.degree(i*m+j)==2]
        for j in range(0,len(boundary),3):
            v = len(graph)
            graph.add_edges_from((v,u) for u in boundary[j:j+3])
    assert set(dict(graph.degree).values())=={3} and nx.is_bipartite(graph) and nx.check_planarity(graph)[0]
    return graph


def growing_hosts():
    for h in (1,2,4):
        host = ring_grid(h)
        rich,_ = triangle_rich_cubic(host)
        old,nodes,ends = acquire_ornaments(rich)
        assert len(old) == len(host) and len(nodes) == 19*len(old)
        # Contract each pair of consecutive ring vertices. Every branch set
        # is connected and the cylinder contains the stated square grid minor.
        m = 6*h
        branches = {(i,j):{i*m+2*j,i*m+2*j+1} for i,j in product(range(h+1),repeat=2)}
        grid = nx.grid_2d_graph(h+1,h+1)
        for a,b in grid.edges():
            assert any(host.has_edge(u,v) for u in branches[a] for v in branches[b])
        for branch in branches.values():
            assert host.has_edge(*branch)
        if h <= 2:
            faces = plane_faces(rich)
            for j in range(len(ends)):
                for start in (len(old)+12*j+2,len(old)+12*j+7):
                    ornament = set(nodes[start:start+5])
                    shared = [f for f in faces if f & ornament and f-ornament]
                    assert len(shared)==1 and ornament-shared[0]
        law = OrdinarySpinLaw(old,nodes,ends,dict.fromkeys(nodes,0),1,grid_weight(COLD_CELL)**(2*len(nodes)+31))
        assert law.examined==2 and len(law.ground)==1
        print("growing grid witness",h,len(old),len(nodes),"private faces >=",3*len(old),
              "one-error original words examined",law.examined,flush=True)


def registered_named_control(reference=FewFieldReference):
    original = nx.MultiGraph([(0,1)]*3)
    rich,_ = triangle_rich_cubic(original)
    n = len(rich)
    blocks,factors = registered_inventory(rich)
    masks = [sum(1<<(i-1) for i in block) for block in blocks]
    records = [(masks[u]|masks[v],t) for u,v,t,m in factors for _ in range(m)]
    fibers = BufferedSitePrograms(records,120*n,n)
    field = 5
    frame = Random(339402).getrandbits(120*n)
    for j in range(3*n):
        mask = masks[n+j]
        if ((frame&mask).bit_count()&1) != ((field>>(j//3))&1):
            frame ^= mask&-mask
    # The source receives only the permitted signed records and observed pin values.
    ref = reference(fibers,frame,grid_weight(COLD_CELL))
    law=ref.spins
    levels = histogram(law.n,law.ends,law.field)
    actual = sum(m*law.q**(e-law.floor) for e,m in levels.items())
    ground_tv = (actual-law.g)/actual
    assert 0 < ground_tv < (1<<n)*law.q/law.g
    print("R107 exact ground-only TV",float(ground_tv),"proposal denominator bits",
          (law.ground_envelope*law.q.denominator+(1<<n)*law.q.numerator).bit_length(),flush=True)
    for label,named in (("exact",ref.draw(Random(719123))),
                        ("tail",ref.lift(ref.spins.parities(forced_tail(ref.spins)),Random(101791)))):
        assert named&fibers.pinned == frame&fibers.pinned
        logical = sum(((named&mask).bit_count()&1)<<i for i,mask in enumerate(masks[:n]))
        print("registered received draw",label,"decoded logical",hex(logical),flush=True)
        registered_literal_replay(rich,field,logical,named_exterior=named)


if __name__=="__main__":
    growing_hosts()
    registered_named_control()
    recovered_controls()
