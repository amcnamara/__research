"""Independent native traces with gate pins, rare histories and weighted-support counts."""

from fractions import Fraction
from itertools import product
from math import prod
from random import Random

from binary_guard_marginal_on_reordered_matching_covers import GuardFiber, integrated_guard_wire
from check_sampling_the_full_weighted_guard_cover import literal_clause, literal_packet
from completing_matching_lanes_from_gate_copies import GateCopyLaw
from exact_mixture_of_weakly_coupled_source_phases import log_series
from inactive_matching_guard_degree_scale import original_gate_word
from rounding_partly_active_guarded_matchings import GuardDecoder
from sampling_the_full_weighted_guard_cover import NativeGuard, bit_index, conditional_packet, scatter


def literal_weight(rows,n,h,g,occ,beta):
    vals = [[(g >> i)&1] for i in range(n)]
    guard = tuple((h >> j)&1 for j in range(n+len(rows)))
    w = prod(literal_packet((guard[j-1],x),(0,1),beta) for j,x in enumerate(guard))
    for i in range(n):
        w *= literal_packet((vals[i][0],guard[i]),(0,1),beta)
    for j,row in enumerate(rows):
        raw = tuple((occ >> (3*j+k))&1 for k in range(3))
        for v,b in zip(row,raw,strict=True):
            vals[abs(v)-1].append(b)
        w *= literal_clause(tuple(int(v<0) for v in row),(guard[n+j],*raw),beta) << (beta*guard[n+j])
    for group in vals:
        if len(group) > 1:
            strength = beta*max(1,(len(group)-1)//2)
            w *= prod(literal_packet((group[j-1],x),(0,1),strength) for j,x in enumerate(group))
    return w


def atom_restore(s,w,choices):
    native = s.native
    decoder = GuardDecoder(native.parent)
    matching = native.matching(w,choices,decoder)
    assert original_gate_word(decoder,matching,len(s.lanes)) == s.gate_word
    assert decoder.decode(matching).cost == native.energy(w,choices)
    assert w & s.fiber.pinned_mask == s.fiber.pinned_word
    mass = Fraction(s.raw_weight(w))
    for private,external,table in native.local:
        weights = table[bit_index(external,w)]
        mass *= Fraction(weights[bit_index(private,w)],sum(weights))
    for t,k,a in zip(native.contacts,native.factors.weights,choices,strict=True):
        weights = conditional_packet(t,k,native.beta,w)
        mass *= Fraction(weights[a],sum(weights))
    assert mass == native.atom_integer(w,choices)


def small_laws():
    rows = ((-1,3,-2),)
    rng = Random(67021)
    raw_checks = full = counts = moments = 0
    for h in range(16):
        partitions,weights = [],[]
        for g in range(8):
            s = GateCopyLaw(rows,3,h,g)
            ports = s.native.local[0][1][1:]
            local = []
            for x in range(8):
                w = s.fiber.pinned_word | scatter(ports,x) | scatter(tuple(l[0] for l in s.lanes),g)
                expected = literal_weight(rows,3,h,g,x,256)
                assert s.raw_weight(w) == expected
                local.append(expected)
                raw_checks += 1
            z = sum(local)
            lo,hi = s.partition_bounds(Fraction(1,1 << 260))
            assert lo <= z <= hi and hi <= (1+Fraction(1,1 << 260))*lo
            assert s.reference_mass <= z <= s.independent_mass()
            counts += 1
            if g in (0,3,7) and h in (0,6,15):
                word,choices = s.draw(rng)
                atom_restore(s,word,choices)
                interval = s.conditional_atom_bounds(word,choices,Fraction(1,1 << 260))
                honest = Fraction(s.native.atom_integer(word,choices),z)
                assert interval[0] <= honest <= interval[1]
                for pin in (s.lanes[0][0],s.fiber.guard_sites[0]):
                    assert s.conditional_atom_bounds(word ^ (1<<pin),choices,1) == (0,0)
                full += 1
            partitions.append(z)
            weights.append(local)
        Z = sum(partitions)
        q = [Fraction(1+(x%3),15) for x in range(8)]
        assert sum(q) == 1
        marginal = sum(Fraction(z,Z)**2/qx for z,qx in zip(partitions,q,strict=True))
        lifted = sum(Fraction(w,Z)**2/(q[x]*Fraction(w,partitions[x]))
                     for x in range(8) for w in weights[x])
        assert lifted == marginal
        moments += 1
    return raw_checks,counts,full,moments


def heat_bath_and_pins():
    rows = ((1,-2,3),(-2,-1,3))
    beta = 128
    s = GateCopyLaw(rows,3,0,5,beta)
    root = 0
    d = s.degrees[root]
    wire = integrated_guard_wire(beta,max(1,d//2))
    b = (s.gate_word>>root)&1
    ports = s.orders[root]
    elsewhere = tuple(v for i,row in enumerate(s.orders) if i != root for v in row)
    ready = []
    for x in range(1 << d):
        flips = scatter(ports,x)
        bits = [b]+[b ^ ((flips>>v)&1) for v in ports]
        wire_ratio = Fraction(prod(wire[bits[i-1]][v] for i,v in enumerate(bits)),wire[b][b]**len(bits))
        changed = [f for f in s.flips[root] if (flips>>f.site)&1]
        envelope = wire_ratio*prod(f.envelope for f in changed)
        ready.append((flips,changed,envelope))
    assert sum(row[2] for row in ready) == 1+s.excess[root]
    pairs = 0
    totals = [0]*(len(s.blocks)+1)
    for y in range(1 << len(elsewhere)):
        ext = s.reference ^ scatter(elsewhere,y)
        for x,(flips,changed,envelope) in enumerate(ready):
            acceptance = prod(Fraction(f.cutoff(ext),f.size) for f in changed)
            assert Fraction(s.raw_weight(ext^flips),s.raw_weight(ext)) == envelope*acceptance
            pairs += 1
            changed_blocks = {i for i,mask in enumerate(s.orders)
                              if any((((ext^flips)^s.reference)>>v)&1 for v in mask)}
            for i in range(len(totals)):
                if all(v>=i for v in changed_blocks):
                    totals[i] += s.raw_weight(ext^flips)
    assert totals[-1] == s.reference_mass
    vacancies = [Fraction(b,a) for a,b in zip(totals,totals[1:])]
    assert min(vacancies) >= Fraction(4,5)
    assert Fraction(s.reference_mass,prod(vacancies)) == totals[0]
    rng = Random(388)
    for i in range(3):
        actual = s._past(rng,(i,),{j:s.constant_lanes[j] for j in range(i)})
        assert actual & (1<<s.lanes[i][0]) == s.constant_lanes[i] & (1<<s.lanes[i][0])
    return pairs,len(vacancies)


class Replay:
    def __init__(self, stream):
        self.stream = iter(stream)

    def randrange(self, limit):
        value = next(self.stream)
        result = limit-1 if value is None else value
        assert 0 <= result < limit
        return result


def rare_updates():
    s = GateCopyLaw(((1,2,3),),3,0,0)
    f, = s.flips[0]
    assert min(f.cutoffs) < max(f.cutoffs)
    changed = 1 << f.site
    options,parents = s.update_map(0,Replay((0,min(f.cutoffs),None)))
    assert parents == (1,2) and len(options) == 2
    for x in range(4):
        ext = scatter(f.exterior,x)
        assert s.resolve(options,ext) == (changed if f.cutoffs[x] > min(f.cutoffs) else 0)
    # Both a returned defect and an exterior-dependent rejection occur with positive
    # probability. Force only this one time's native randomness, then restore all registers.
    normal = s.update_map
    first = True
    def marked(i,rng):
        nonlocal first
        if first and i == 0:
            first = False
            return normal(0,Replay((0,0,None)))
        return normal(i,rng)
    s.update_map = marked
    w,choices = s.draw(Random(309834))
    assert w & changed and not ((w>>s.lanes[0][0])&1)
    atom_restore(s,w,choices)
    return 4,s.native.energy(w,choices)


def count_geometry():
    rows = ((-1,2,3),(3,-4,5))
    s = GateCopyLaw(rows,5,0,21,256)
    checked = 0
    for order in range(1,7):
        direct = log_series(s.induced_series(range(5),order))
        assert s.log_coefficients(order) == direct
        expected = {frozenset(i for i in range(5) if (mask>>i)&1) for mask in range(1,32)}
        expected = {u for u in expected if sum(s.degrees[i] for i in u) <= order}
        for u in list(expected):
            seen = {min(u)}
            while True:
                later = seen | (set().union(*(s.neighbors[i] for i in seen)) & u)
                if later == seen:
                    break
                seen = later
            if seen != u:
                expected.remove(u)
        assert set(s.weighted_supports(order)) == expected
        checked += len(expected)
    # Exercise the actual log truncation at measured beta=16, on honest disjoint
    # copies. Each component has its own three original labels in the same print.
    many = tuple((3*i+1,3*i+2,3*i+3) for i in range(10))
    warm = GateCopyLaw(many,30,0,0,16)
    assert all(e*(1 << (12*d)) <= 1 for e,d in zip(warm.excess,warm.degrees,strict=True))
    tol = Fraction(1,1 << 12)
    assert warm.independent_mass() > warm.reference_mass*(1+tol)
    # Common guard factors cancel in the relative mass; raw components are independent.
    small = GateCopyLaw(((1,2,3),),3,0,0,16)
    exact = warm.reference_mass*sum(small.induced_series(range(3),3))**10
    low,high = warm.partition_bounds(tol)
    assert low <= exact <= high <= (1+tol)*low
    return checked,exact.numerator.bit_length()


def arbitrary_degree():
    beta = 128
    rng = Random(599712)
    controls = []
    for D in (1,3,5,16,49):
        # The high-degree ring meets 2D distinct old names, each on one row.
        rows = tuple((1,2*j+2,-(2*j+3)) for j in range(D))
        n = 2*D+1
        s = GateCopyLaw(rows,n,0,(1 << n)//3,beta)
        assert max(map(len,s.neighbors)) == 2*D
        assert all(r*(1 << (12*d)) <= 1 for d,r in zip(s.degrees,s.excess,strict=True))
        assert s.offspring_bound < Fraction(1,1 << 100)
        lo,hi = s.partition_bounds(Fraction(1,1 << 80))
        assert hi <= (1+Fraction(1,1 << 80))*lo
        atom_restore(s,*s.draw(rng))
        controls.append((D,len(s.neighbors[0]),s.offspring_bound.numerator.bit_length()
                         -s.offspring_bound.denominator.bit_length()))
    # Every clause guard is active and every pinned literal here is true, so no
    # incident occurrence can gain a ground state by changing its own pinned bit.
    rows = ((1,-2,3),)*8
    s = GateCopyLaw(rows,3,((1 << 8)-1)<<3,5,beta)
    assert all(r*(1 << (12*d)) < 1 for d,r in zip(s.degrees,s.excess,strict=True))
    atom_restore(s,*s.draw(rng))
    return controls


def active_comparisons():
    # A nontrivial measured certificate at a warmer temperature exercises the
    # randomized vacancy counter in the absence of the stronger decay bound.
    s = GateCopyLaw(((1,2,3),),3,8,0,12)
    exact = s.reference_mass*sum(s.induced_series(range(3),3))
    assert s.independent_mass() > Fraction(5,4)*s.reference_mass
    assert max(s.excess) > Fraction(1,1 << 12)
    estimate = s.vacancy_estimate(Fraction(1,4),Fraction(1,4),Random(43219))
    assert abs(estimate/exact-1) < Fraction(1,25)
    beta = 256
    rows = ((1,2,3),)*3
    try:
        GateCopyLaw(rows,3,7 << 3,0,beta)
    except ValueError as err:
        assert "lane envelopes" in str(err)
    else:
        raise AssertionError("three adversarial active occurrences escaped the envelope test")
    native = NativeGuard(rows,3,beta)
    fiber = GuardFiber(native,7 << 3)
    ref = fiber.pinned_word
    lifted = ref | sum(1 << (v-1) for v in native.parent.copies[1][1:])
    weight = lambda w: prod(t.weights[bit_index(t.sites,w)] for t in fiber.tables)
    assert weight(lifted)*21**3 >= weight(ref)*(1 << (2*beta))
    sites = tuple(v for _,outer,_ in native.local for v in outer[1:])
    words = [ref | scatter(sites,x) for x in range(1 << len(sites))]
    weights = [weight(w) for w in words]
    assert weights[0]*(1 << (2*beta)) < sum(weights)*21**3
    rng = Random(33231)
    r = rng.randrange(sum(weights))
    for w,value in zip(words,weights,strict=True):
        if r < value:
            full,choices = native.complete(w,rng)
            decoder = GuardDecoder(native.parent)
            matching = native.matching(full,choices,decoder)
            assert original_gate_word(decoder,matching,3) == 0
            assert decoder.decode(matching).cost == native.energy(full,choices)
            break
        r -= value
    return float(estimate/exact),len(words),native.energy(full,choices)


if __name__ == "__main__":
    print("literal outer atoms, gate partitions, complete draws, lifted moments",small_laws(),flush=True)
    print("conditional alias proposals and exact prefix vacancies",heat_bath_and_pins(),flush=True)
    print("forced neighboring choices and realized full defect energy",rare_updates(),flush=True)
    print("weighted connected sets and measured positive native count",count_geometry(),flush=True)
    print("unbounded-degree star controls and dense favorable activity",arbitrary_degree(),flush=True)
    print("measured vacancy estimate and three adverse active rows",active_comparisons(),flush=True)
