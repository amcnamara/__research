"""Literal tests of partially free gate masses, shared-gate correlations and full matchings."""

from fractions import Fraction
from itertools import combinations, product
from math import prod
from random import Random

from binary_guard_marginal_on_reordered_matching_covers import integrated_guard_wire
from check_completing_matching_lanes_from_gate_copies import literal_weight
from check_sampling_the_full_weighted_guard_cover import literal_clause, literal_trace
from exact_mixture_of_weakly_coupled_source_phases import log_series
from inactive_matching_guard_degree_scale import (
    InactiveLossCompiler, OrbitPacket, inactive_table, original_gate_word)
from rounding_partly_active_guarded_matchings import GuardDecoder
from sampling_the_full_weighted_guard_cover import bit_index, conditional_packet
from summing_free_gate_copies_in_the_inactive_matching_print import FreeGateLaw, ring_for


def restore(law,rng):
    w,a = law.draw(rng)
    native = law.native
    decoder = GuardDecoder(native.parent)
    matching = native.matching(w,a,decoder)
    old = original_gate_word(decoder,matching,len(law.lanes))
    assert all(((old>>v)&1) == x for v,x in law.pins.items())
    assert not (w & law.fiber.pinned_mask)
    assert decoder.decode(matching).cost == native.energy(w,a)
    return w,a,old


def residual_pins():
    rows = ((-1,3,2),)
    rng = Random(776119)
    atoms = partitions = restored = 0
    for size in (2,3):
        for names in combinations(range(3),size):
            for labels in product((0,1),repeat=size):
                pins = dict(zip(names,labels,strict=True))
                law = FreeGateLaw(rows,3,pins)
                gates = [g for g in range(8) if all(((g>>i)&1)==v for i,v in pins.items())]
                z = 0
                ground = 0
                for g in gates:
                    for x in range(8):
                        value = literal_weight(rows,3,0,g,x,256)
                        z += value
                        if x == bit_index(law.rows[0],g):
                            ground += value
                        atoms += 1
                assert law.reference_mass == ground
                lo,hi = law.partition_bounds(Fraction(1,1 << 300))
                assert lo == hi == z
                partitions += 1
                if labels == (0,)*size:
                    w,a,_ = restore(law,rng)
                    lo,hi = law.conditional_atom_bounds(w,a,Fraction(1,1 << 300))
                    assert lo == hi == Fraction(law.native.atom_integer(w,a),z)
                    assert law.conditional_atom_bounds(w ^ (1 << law.lanes[names[0]][0]),a,1) == (0,0)
                    restored += 1
    for pins in ({},{1:1}):
        try:
            FreeGateLaw(rows,3,pins)
        except ValueError as e:
            assert "does not factor" in str(e)
        else:
            raise AssertionError("a genuine signed interaction escaped the product recognition")
    return atoms,partitions,restored


def shared_gate():
    beta = 256
    table = inactive_table(beta)
    law = FreeGateLaw(((1,2,3),(4,5,3)),5,{v:0 for v in (0,1,3,4)})
    assert 3 in law.neighbors[0] and law.incident[0].isdisjoint(law.incident[3])
    p = law.chance[2]
    r0,r1 = Fraction(table[1],table[0]),Fraction(table[5],table[4])
    ratio = law.rings[0].ratio(1)
    a,b,ab = [law.component_activity(frozenset(vs)) for vs in ((0,),(3,),(0,3))]
    assert ab-a*b == ratio**2*p*(1-p)*(r0-r1)**2 > 0
    compare = 0
    for order in (3,6,9,12):
        assert law.log_coefficients(order) == log_series(law.induced_series(range(5),order))
        compare += order
    # Two disjoint free-gate footprints allow separate sampled microscopic labels.
    s = FreeGateLaw(((-1,2,3),(4,5,-6)),6,{0:0,1:1,3:1,4:0})
    s.gas.sample = lambda host,rng: {frozenset({0}),frozenset({3})}
    w,choices,g = restore(s,Random(19008))
    for i in (0,3):
        assert (1 & (w>>s.orders[i][0])) != ((g>>i)&1)
    weight = prod(t.weights[bit_index(t.sites,w)] for t in s.fiber.tables)
    for private,exterior,tabs in s.native.local:
        options = tabs[bit_index(exterior,w)]
        weight *= Fraction(options[bit_index(private,w)],sum(options))
    for edges,k,choice in zip(s.native.contacts,s.native.factors.weights,choices,strict=True):
        options = conditional_packet(edges,k,256,w)
        weight *= Fraction(options[choice],sum(options))
    assert weight == s.native.atom_integer(w,choices)
    return compare,2


def sign_balanced():
    beta = 256
    orbit = tuple(row for row,_ in OrbitPacket((1,2,3),1,0,0).row_types())
    law = FreeGateLaw(orbit,3)
    assert law.free == {0,1,2} and len(set(law.odds.values())) == 1
    actual = literal_trace(orbit,3,beta,guard_word=0)[0]
    a,b = law.partition_bounds(Fraction(1,1 << 512))
    assert a <= actual <= b and b <= (1+Fraction(1,1 << 512))*a
    rng = Random(21489)
    restored = [restore(law,rng)[2] for _ in range(2)]
    # A grid minor in the original graph; the third name on each edge is private.
    side = 3
    edges = [(i,j) for i in range(side**2) for j in (i+1,i+side)
             if j < side**2 and (j != i+1 or j//side == i//side)]
    rows = tuple(row for k,(i,j) in enumerate(edges)
                 for row,_ in OrbitPacket((i+1,j+1,side**2+k+1),3,0,0).row_types())
    grid = FreeGateLaw(rows,side**2+len(edges))
    w,choices,g = restore(grid,Random(12801))
    assert len(grid.free) == 21 and len(rows) == 96
    return actual.bit_length(),restored,len(grid.free),len(choices),grid.native.energy(w,choices)


def literal_compiler():
    beta = 256
    rows = ((1,-2,3),)
    c = InactiveLossCompiler(rows,beta=beta)
    balances = 0
    # Compare the complete 522-bit multiplicities as exponent vectors of the
    # eight distinct physical inputs. No floating point or expansion over repetitions.
    for p in c.packets:
        counts = list(p.row_types())
        for x in range(8):
            signs = [sum((lit<0)<<j for j,lit in enumerate(row)) for row,_ in counts]
            spectrum = [sum(n for sign,(_,n) in zip(signs,counts,strict=True) if sign^x == i)
                        for i in range(8)]
            for i,n in enumerate(spectrum):
                preferred = (x&p.mask).bit_count()%2 == p.preferred_parity
                assert n == 1+p.repeats*int((i&p.mask).bit_count()%2 == int(preferred))
                balances += 1
        assert len([i for i in p.names[:p.mask.bit_count()] if i>c.old_names]) <= 1
    # Full finite packet writer, real fixed temperature, all AND/filler gates unpinned.
    prototype = tuple(row for p in c.packets
                      for row,n in OrbitPacket(p.names,p.mask,p.preferred_parity,1).row_types()
                      for _ in range(n))
    original = 1
    pins = {i:(original>>i)&1 for i in range(c.old_names)}
    law = FreeGateLaw(prototype,c.names,pins,beta)
    assert len(law.free) == 21
    w,a,g = restore(law,Random(603552))
    old = g & 7
    assert old == original and any(((old>>(abs(t)-1))&1)==(t>0) for t in rows[0])
    # Independent absolute empty-defect weight: sum the single AND explicitly;
    # the twenty filler gates have their actual two thermal weights.
    g0,g1 = (entry[0] for entry in integrated_guard_wire(beta))
    base = g0**(c.names+len(prototype))
    for group in law.orders:
        diagonal = integrated_guard_wire(beta,max(1,len(group)//2))[0][0]
        base *= diagonal**(len(group)+1)
    field = (g0,g1)
    subtotal = 0
    for z in (0,1):
        gates = original | (z<<c.old_names)
        product_weight = prod(field[(gates>>i)&1] for i in range(c.logical))
        for row in prototype:
            bits = tuple((gates>>(abs(v)-1))&1 for v in row)
            product_weight *= literal_clause(tuple(int(v<0) for v in row),(0,*bits),beta)
        subtotal += product_weight
    expected = base*(g0+g1)**(c.names-c.logical)*subtotal
    assert law.reference_mass == expected
    lo,hi = law.partition_bounds(Fraction(1,1 << 100))
    assert expected <= lo <= hi <= expected*(1+Fraction(1,1 << 100))
    # At the actual registered multiplicities all these names are much larger than
    # beta in degree; no counts below require forming the astronomical raw matching.
    bits = [v.bit_length() for v in c.degrees().values()]
    assert min(bits) >= beta and max(bits) < 2*beta+35
    return balances,len(prototype),len(a),law.native.energy(w,a),old,(min(bits),max(bits)),expected.bit_length()


def degree_and_truncation():
    controls = 0
    for D in range(1,10):
        ring = ring_for(D,128)
        w = integrated_guard_wire(128,max(1,D//2))
        for x in range(1,1 << D):
            change = [(x>>i)&1 for i in range(D)]
            for b in (0,1):
                seq = [b]+[c^b for c in change]
                literal = Fraction(prod(w[seq[j-1]][c] for j,c in enumerate(seq)),w[b][b]**(D+1))
                assert literal == ring.ratio(x)
                assert (1 << (D+x.bit_count()))*literal <= ring.rate
                controls += 1
    # Use measured beta=32 so an explicit finite tolerance triggers the analytic
    # tail on ten independent literal components with one free gate each.
    rows = tuple((3*i+1,3*i+2,3*i+3) for i in range(10))
    pins = {v:0 for v in range(30) if v%3 != 2}
    warm = FreeGateLaw(rows,30,pins,32)
    tiny = FreeGateLaw((rows[0],),3,{0:0,1:0},32)
    ratio = sum(tiny.induced_series(range(3),sum(tiny.costs)))
    tol = Fraction(1,1 << 29)
    assert prod(1+r.rate for r in warm.rings) > 1+tol
    lower,upper = warm.partition_bounds(tol)
    exact = warm.reference_mass*ratio**10
    assert lower <= exact <= upper <= (1+tol)*lower
    return controls,exact.numerator.bit_length()


if __name__ == "__main__":
    print("partial-gate literal atoms, exact partitions and complete normalized outputs",residual_pins(),flush=True)
    print("overlapping gate corrections, log coefficients and forced restored components",shared_gate(),flush=True)
    print("unrestricted balanced packets, absolute trace and growing grid control",sign_balanced(),flush=True)
    print("full-multiplicity contrasts, actual finite rows/registers, original readout",literal_compiler(),flush=True)
    print("direction-neutral wire envelopes and positive physical Taylor control",degree_and_truncation(),flush=True)
