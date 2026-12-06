"""Compare exact atom masses and use the original reversible sampler on connected numbered stars."""

from collections import Counter
from fractions import Fraction
from itertools import product
from random import Random

from amplifying_a_reversible_program_on_buffered_named_sat_fibers import native_sample, ordinary_reference
from canceling_unobserved_star_components_in_activity_polynomials import fundamental, indices
from decoding_short_star_syndromes_for_phase_pair_products import row_sum
from check_amplified_named_sat_words_from_reversible_preparations import literal_loss, preparation
from check_private_frames_and_last_cell_native_passage import socket_fixture
from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import transformed
from high_girth_tables_for_balanced_pivot_sources import ordinary_rows
from hot_rows_and_cold_hard_equations_on_the_genuine_sat_restriction import COLD_CELL
from included_rows_at_one_common_sat_temperature import grid_weight
from native_words_at_the_last_sat_temperature_after_a_private_message import LastCellNativeWords
from ordinary_buffered_sat_fiber_from_received_row_errors import BufferedErrorTrellis, trellis_reference
from synthesizing_pauli_clause_updates import parity
from trellis_for_affine_path_evidence import profile
from two_fixed_quantum_programs_on_named_sat_site_neighborhoods import BufferedSitePrograms


def errors_at(rows, word):
    return sum((parity(row & word)^sign)<<i for i,(row,sign) in enumerate(rows))


class ScriptedDraw:
    def __init__(self, choices, residual, planned):
        self.choices, self.residual = choices,residual
        self.planned = iter(planned)

    def randrange(self, high):
        total,ticket = next(self.planned)
        assert high == total and 0 <= ticket < high
        return ticket

    def getrandbits(self, bits):
        assert next(self.planned,None) is None and bits == self.residual
        return self.choices


def compare_atoms(fiber, frame, weight):
    obj = BufferedErrorTrellis(fiber,frame,weight)
    trellis = obj.trellis
    words = [v for v in range(1<<fiber.sites) if (v^frame)&fiber.pinned == 0]
    masses = {v:weight**errors_at(fiber.records,v).bit_count() for v in words}
    assert obj.partition == sum(masses.values())
    groups = Counter(errors_at(fiber.records,v) for v in words)
    d = len(obj.free_bits)
    assert set(groups.values()) == {1<<d}
    outputs = set()
    for e in groups:
        state = trellis.rhs
        path_probability = Fraction(1)
        plan = []
        for i,j in enumerate(trellis.order):
            old = state
            zero = trellis.weights[0]*trellis.backward[i+1].get(old,0)
            denom = trellis.backward[i][old]
            if e>>j & 1:
                state ^= trellis.columns[j]
                mass,ticket = denom-zero,zero
            else:
                mass,ticket = zero,0
            path_probability *= Fraction(mass,denom)
            plan.append((denom,ticket))
        assert state == 0
        for c in range(1<<d):
            v = obj.draw(ScriptedDraw(c,d,plan))
            assert v in masses and errors_at(fiber.records,v)==e and v not in outputs
            assert path_probability/(1<<d) == masses[v]/obj.partition
            outputs.add(v)
    assert outputs == set(words)
    # Exercise the parent enumeration on the same physical atoms, including its exact interval endpoints.
    lo = min(errors_at(fiber.records,v).bit_count() for v in words)
    hi = max(errors_at(fiber.records,v).bit_count() for v in words)
    scale = weight.denominator**hi
    units = [int(masses[v]*scale)//weight.numerator**lo for v in words]
    total = sum(units)
    start = 0
    for v,tickets in zip(words,units,strict=True):
        assert ordinary_reference(fiber,frame,weight,ScriptedDraw(0,0,[(total,start)])) == v
        assert ordinary_reference(fiber,frame,weight,ScriptedDraw(0,0,[(total,start+tickets-1)])) == v
        start += tickets
    assert start == total
    if len(groups) < 1 << len(fiber.records):
        impossible = next(e for e in range(1<<len(fiber.records)) if e not in groups)
        try:
            obj.lift(impossible,0)
        except ValueError:
            pass
        else:
            raise AssertionError("an infeasible error was lifted")
    return len(words)


def small_fibers():
    rng = Random(7163308)
    count = 0
    instances = 0
    for n in range(1,9):
        for step in range(15):
            rows = [(rng.randrange(1,1<<n),rng.randrange(2)) for _ in range(rng.randrange(1,8))]
            if step%3 == 0:
                rows.append((rows[0][0],1-rows[0][1]))
            obj = BufferedSitePrograms(rows,n,1)
            for weight in (Fraction(1),Fraction(1,4),Fraction(3,5)):
                count += compare_atoms(obj,rng.getrandbits(n),weight)
                instances += 1
    triangle = BufferedSitePrograms([(3,0),(12,0),(24,1),(20,0)],5,1)
    fixture = BufferedErrorTrellis(triangle,1,Fraction(1,4))
    assert fixture.partition == Fraction(49,128) and max(fixture.trellis.widths)==1
    for order in ((0,0,1,2),):
        try:
            BufferedErrorTrellis(triangle,0,1,order=order)
        except ValueError:
            pass
        else:
            raise AssertionError("invalid received order accepted")
    try:
        BufferedErrorTrellis(triangle,0,1,width_limit=0)
    except ValueError:
        pass
    else:
        raise AssertionError("width budget ignored")
    print("enumerated fiber laws, all named atoms, triangle partition and width",instances,count,
          fixture.partition,max(fixture.trellis.widths),flush=True)


def chain_print(cells,decorated,seed, *, spaced_centers=0):
    # A base vertex is represented by thirty names. All first-coordinate choices are made by the reader.
    chain = [(2*i,2*i+1,2*i+2) for i in range(cells)]
    blocks = [list(range(30*v+1,30*v+31)) for v in range(2*cells+1)]
    stars = []
    for triangle in chain:
        for u,v in ((triangle[0],triangle[1]),(triangle[1],triangle[2]),(triangle[2],triangle[0])):
            star = tuple(x for pair in zip(blocks[u],blocks[v],strict=True) for x in pair)
            stars.append((len(stars),star))
    rows = ordinary_rows(stars)
    microscopic = [clause for group in print_native(rows,decorated)[2] for clause in group]
    printed,mapping = transformed(microscopic,Random(seed))
    if spaced_centers:
        low = [abs(mapping[blocks[2*(8*i+3)+1][0]]) for i in range(spaced_centers)]
        all_names = {abs(v) for v in mapping.values()}
        renaming = {v:i+1 for i,v in enumerate(low+sorted(all_names-set(low)))}
        printed = [tuple(renaming[abs(v)] if v>0 else -renaming[-v] for v in row) for row in printed]
    return LastCellNativeWords(printed)


def independent_cycle_obstructions(rows,sites):
    # Columns with identical incidence recover each thirty-name block even after switching and renumbering.
    columns = [sum(((r>>i)&1)<<j for j,r in enumerate(rows)) for i in range(sites)]
    copies = Counter(columns)
    assert set(copies.values()) == {30}
    _,cycles = fundamental(rows)
    assert all(c.bit_count()==3 for c in cycles) and sum(c.bit_count() for c in cycles)==len(rows)
    assert sum(cycles) == (1<<len(rows))-1 and len(set(cycles))==len(cycles)
    return cycles


def numbered(cells,decorated):
    native = chain_print(cells,decorated,61900+10*cells+decorated)
    rng = Random(431070+cells+decorated)
    addresses = rng.sample(range(len(native.rows)),len(native.rows))
    cold = grid_weight(COLD_CELL)
    damaged = 1 << (cells%len(addresses))
    records = native.restriction(addresses,damaged)
    cycles = independent_cycle_obstructions([r for r,_ in records],len(native.sites))
    signs = sum(h<<i for i,(_,h) in enumerate(records))
    assert sum(parity(signs & c) for c in cycles) == cells-1
    names = {abs(v) for clause in native.printed for v in clause}
    oracle,_,_ = preparation(3,4,True)
    for count in sorted({1,max(1,cells//8)}):
        fiber = BufferedSitePrograms(records,len(native.sites),count)
        assert len(fiber.changed) <= 4*count and not fundamental([records[j][0] for j in fiber.changed])[1]
        pinned_blocks,rem = divmod(fiber.pinned.bit_count(),30)
        assert rem==0 and pinned_blocks<=5*count
        frame = rng.getrandbits(fiber.sites)
        fit = BufferedErrorTrellis(fiber,frame,cold,width_limit=8)
        raw_width = max(profile(fit.trellis.columns,tuple(range(len(records))))[0])
        last = {(cycle & -cycle).bit_length()-1 for cycle in cycles}
        bad_order = [j for j in range(len(records)) if j not in last]+sorted(last)
        bad_width = max(profile(fit.trellis.columns,bad_order)[0])
        assert bad_width >= cells-pinned_blocks
        rank = len(fit.pivots)
        free = len(native.sites)-fiber.pinned.bit_count()
        assert free == 30*rank and len(fit.free_bits)==29*rank
        forced = [j for j,(r,_) in enumerate(records) if not r & ~fiber.pinned]
        # Count dependencies that independent triangle samplers plus all pinned-row tests would miss.
        local = [*cycles,*(1<<j for j in forced)]
        missing_rank = (len(records)-rank)-len(fundamental(local)[0])
        rec = []
        def reference(obj,g,w,random):
            result = BufferedErrorTrellis(obj,g,w,width_limit=8)
            assert result.trellis.order==fit.trellis.order
            y = result.draw(random)
            rec.append((g,y))
            return y
        scores = []
        for eps in (0,Fraction(1,8)):
            loss,word = native_sample(native,addresses,damaged,count,oracle,rng,reference=reference,epsilon=eps)
            assert loss == literal_loss(native.printed,word,names)
            assert (rec[-1][0]^rec[-1][1]) & fiber.pinned == 0
            scores.append(loss)
        print("chain cells, printer, centers, rows/changed/free, error and lift ranks, input/chosen/hostile widths, "
              "extra checks, full losses, physical rows",cells,decorated,count,(len(records),len(fiber.changed),free),
              (rank,len(fit.free_bits)),(raw_width,max(fit.trellis.widths),bad_width),missing_rank,scores,
              len(native.printed),flush=True)
        if cells>=48 and count>1:
            assert missing_rank>=1 and raw_width>8


def frame_information(decorated):
    # A fully received numbering with four separated buffer components, independently recoverable from incidence.
    cells,centers = 32,4
    native = chain_print(cells,decorated,8073+decorated,spaced_centers=centers)
    records = native.restriction(range(len(native.rows)),1)
    fiber = BufferedSitePrograms(records,len(native.sites),centers)
    assert fiber.centers==(1<<centers)-1
    graph = {}
    representatives = {}
    for site in indices(fiber.pinned):
        incidence = sum(((r>>site)&1)<<j for j,(r,_) in enumerate(records))
        representatives.setdefault(incidence,1<<site)
        graph.setdefault(incidence,set())
    fixed_rows = sum(1<<j for j,(r,_) in enumerate(records) if not (r & ~fiber.pinned))
    for j in indices(fixed_rows):
        u,v = [a for a in representatives if a>>j & 1]
        graph[u].add(v)
        graph[v].add(u)
    unseen = set(graph)
    directions = []
    while unseen:
        todo = [min(unseen)]
        component = set()
        while todo:
            v = todo.pop()
            if v not in component:
                component.add(v)
                todo.extend(graph[v]-component)
        unseen -= component
        directions.append(sum(representatives[v] for v in component))
    assert len(directions)==centers
    fit = BufferedErrorTrellis(fiber,0,Fraction(1,4))
    global_keys = Counter()
    fixed_keys = set()
    for choice in range(1<<centers):
        g = row_sum(directions,choice)
        err = errors_at(records,g)
        fixed_keys.add(err & fixed_rows)
        global_keys[row_sum(fit.trellis.columns,err)] += 1
    assert len(fixed_keys)==1 and len(global_keys)==1<<(centers-1) and set(global_keys.values())=={2}
    print("separated buffer components, equal local observations, distinct global cosets, multiplicity",
          centers,len(fixed_keys),len(global_keys),set(global_keys.values()),flush=True)


def existing_socket():
    for decorated in (False,True):
        native,keep = socket_fixture(decorated,Random(291770+decorated),copies=64)
        obj = BufferedSitePrograms(native.restriction(keep,1<<3),len(native.sites),2)
        assert obj.sites-obj.pinned.bit_count()==2
        g = Random(8172).getrandbits(obj.sites)
        fit = BufferedErrorTrellis(obj,g,grid_weight(COLD_CELL))
        free = [i for i in range(obj.sites) if not (obj.pinned>>i)&1]
        brute = sum(grid_weight(COLD_CELL)**errors_at(obj.records,(g&obj.pinned)|
                    sum(x<<j for x,j in zip(bits,free,strict=True))).bit_count()
                    for bits in product((0,1),repeat=2))
        assert brute == fit.partition
        oracle,_,_ = preparation(3,4)
        score,word = native_sample(native,keep,1<<3,2,oracle,Random(9458),reference=trellis_reference)
        assert score == literal_loss(native.printed,word,{abs(v) for row in native.printed for v in row})
        print("published 256-pivot socket, printer, free names, chosen width, native loss, rows",
              decorated,len(free),max(fit.trellis.widths),score,len(native.printed),flush=True)


if __name__ == "__main__":
    small_fibers()
    for cells in (6,24,64):
        for decorated in (False,True):
            numbered(cells,decorated)
    for decorated in (False,True):
        frame_information(decorated)
    existing_socket()
