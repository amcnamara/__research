"""Literal full-clamp probabilities, dependency maps and positive native matching draws."""

from fractions import Fraction
from itertools import product
from math import prod
from random import Random

from binary_guard_marginal_on_reordered_matching_covers import integrated_guard_wire, pin_table
from check_sampling_the_full_weighted_guard_cover import literal_clause, literal_packet, literal_trace
from rounding_partly_active_guarded_matchings import GuardDecoder
from sampling_mostly_inactive_binary_matching_guards import (
    BETA, CLAUSE_SCALE, EXCESS, MARK_DENOMINATOR, MostlyInactiveGuard, append_inactive_path, last_update)
from sampling_the_full_weighted_guard_cover import Elimination, bit_index, conditional_packet, scatter


def outer_weight(sampler, word):
    return prod(t.weights[bit_index(t.sites, word)] for t in sampler.fiber.tables)


def lane_weight(name, sampler, word):
    copies = tuple(v-1 for v in sampler.native.parent.copies[name])
    bits = tuple((word >> v)&1 for v in copies)
    g = (sampler.fiber.pinned_word >> sampler.fiber.guard_sites[name-1])&1
    w = integrated_guard_wire(BETA, max(1, (len(bits)-1)//2))
    return literal_packet((bits[0],g), (0,1), BETA)*prod(w[x][y] for x,y in
        zip(bits, bits[1:]+bits[:1], strict=True))


def complete_records(sampler, count, rng, *, check_atom=False):
    decoder = GuardDecoder(sampler.native.parent)
    costs = []
    for _ in range(count):
        word, choices = sampler.draw(rng)
        assert (word & sampler.fiber.pinned_mask) == sampler.fiber.pinned_word
        physical = sampler.native.matching(word, choices, decoder)
        E = sampler.native.energy(word, choices)
        assert decoder.decode(physical).cost == E
        target = sampler.fiber.atom_integer(word, choices)
        assert target == 1 << (BETA*(sampler.native.ceiling-E))
        if check_atom:
            generated = Fraction(outer_weight(sampler,word))
            for private,external,conditionals in sampler.native.local:
                options = conditionals[bit_index(external,word)]
                generated *= Fraction(options[bit_index(private,word)],sum(options))
            for contacts,weight,chosen in zip(sampler.native.contacts,sampler.native.factors.weights,choices,strict=True):
                options = conditional_packet(contacts,weight,BETA,word)
                generated *= Fraction(options[chosen],sum(options))
            assert generated == target
        costs.append(E)
    return costs


def small_clamps():
    rows = ((-1, 2, -3),)
    rng = Random(5935)
    atoms = masses = draws = 0
    for guard in range(16):
        s = MostlyInactiveGuard(rows, 3, guard, blocks=((1,), (2,), (3,)))
        clause, = s.cross
        native_sites = tuple(sorted(s.fiber.graph))
        expected = literal_trace(rows, 3, BETA, guard_word=guard)[0]
        actual = 0
        for x in range(1 << len(native_sites)):
            raw = scatter(native_sites, x)
            weight = outer_weight(s, raw)
            observed = int(bool(guard & 8))
            independent = prod(lane_weight(v, s, raw) for v in (1,2,3))*s.constant
            assert independent * clause.value(raw, observed) == weight
            actual += weight
            atoms += 1
        assert actual == expected
        assert s.independent_mass() == sum(s.constant*CLAUSE_SCALE*prod(
            lane_weight(v, s, scatter(native_sites,x)) for v in (1,2,3))
            for x in range(1 << len(native_sites)))
        masses += 1
        draws += len(complete_records(s, 1, rng, check_atom=True))
    return atoms,masses,draws


class OneMark:
    def __init__(self, seed, cut=0):
        self.rng = Random(seed)
        self.first = True
        self.cut = cut

    def randrange(self, end):
        if end == MARK_DENOMINATOR:
            if self.first:
                self.first = False
                return 0
            return 1
        if end == EXCESS:
            return self.cut
        return self.rng.randrange(end)


def positive_dependencies():
    rows = ((1, 2, 3),)
    sampler = MostlyInactiveGuard(rows, 3, 7)
    c, = sampler.cross
    plan = sampler.base[0]
    sites = tuple(sorted(sampler.fiber.graph))
    own = set(sampler.orders[0])
    outside = tuple(v for v in sites if v not in own)
    count = 0
    for seed in range(40):
        initial, parents = sampler.update_map(0, OneMark(seed))
        assert parents == (1,2) and len(initial) == 2
        first = initial[0][0]
        if first == initial[1][0]:
            continue
        low_word = 0
        high_word = sum(1 << v for v in outside)
        low,high = c.value(first|low_word, False), c.value(first|high_word, False)
        if low > high:
            low, high = high, low
            low_word, high_word = high_word, low_word
        assert CLAUSE_SCALE <= low < high <= CLAUSE_SCALE+EXCESS
        candidates, again = sampler.update_map(0, OneMark(seed, low-CLAUSE_SCALE))
        assert parents == again
        assert sampler.resolve(candidates, low_word) == candidates[1][0]
        assert sampler.resolve(candidates, high_word) == candidates[0][0]
        count += 1
    assert count > 0
    # Check the shifted mark and the first acceptable proposal, for every exterior.
    tables = 0
    for y in range(1 << len(outside)):
        off = scatter(outside, y)
        true = []
        accepted = []
        for x in range(1 << len(own)):
            w = scatter(sampler.orders[0], x)
            value = c.value(w|off, False)
            probability = Fraction(MARK_DENOMINATOR-1, MARK_DENOMINATOR)
            probability += Fraction(value-CLAUSE_SCALE, MARK_DENOMINATOR*EXCESS)
            assert probability == Fraction(value, CLAUSE_SCALE+EXCESS)
            accepted.append(Fraction(lane_weight(1,sampler,w),plan.integer_lower)*probability)
            true.append(outer_weight(sampler,w|off))
        assert all(a*sum(true) == b*sum(accepted) for a,b in zip(accepted,true,strict=True))
        tables += 1
    for size in range(1,8):
        for time in range(-2*size,size):
            for parent in range(size):
                previous = last_update(time,parent,size)
                assert previous < time <= previous+size and previous % size == parent
    return count,tables


def grid(side):
    rows = []
    for u in range(side*side):
        a,b,c = 3*u+1,3*u+2,3*u+3
        rows.extend(((a,-b,c),(-a,b,c),(-a,-b,-c)))
    active = len(rows)
    for u in range(side*side):
        i,j = divmod(u,side)
        for v in ([u+side] if i+1<side else [])+([u+1] if j+1<side else []):
            rows.append((3*u+1,3*v+1,-(3*u+2)))
    n = 3*side*side
    return tuple(rows),n,((1 << active)-1) << n | ((1 << n)-1)//3


def active_blocks():
    stats = []
    rng = Random(47712)
    for side in (2,3,4):
        rows,n,h = grid(side)
        s = MostlyInactiveGuard(rows,n,h)
        assert len(s.blocks) == side**2 and len(s.cross) == 2*side*(side-1)
        assert not s.active_cross and s.offspring_bound < Fraction(1,1 << 220)
        assert all(len(b)==3 for b in s.blocks)
        costs = complete_records(s, 2, rng)
        stats.append((side,len(rows),len(s.cross),costs))
    rows = ((1, -2, 3),(-1, 2, -4))
    residual = MostlyInactiveGuard(rows, 4, 63)
    assert len(residual.active_cross) == 1
    return stats, complete_records(residual, 4, rng, check_atom=True)


def padding_control():
    # One old even-degree lane gains one literal. Its wire strength is unchanged.
    traces = []
    for degree in (2, 6, 30):
        wire = integrated_guard_wire(BETA, degree//2)
        a = wire[0][0]
        for x,y in product((0,1),repeat=2):
            twice = sum(wire[x][b]*wire[b][y] for b in (0,1))
            assert a*wire[x][y] <= twice <= 2*a*wire[x][y]
            traces.append(twice.bit_length())
    # The actual integrated cut includes the inactive third-literal packet.
    work = 0
    w = integrated_guard_wire(BETA)
    signs = (0,1,0)
    for x,y,b,c in product((0,1), repeat=4):
        z = sum(w[x][u]*w[u][y]*literal_clause(signs,(0,u,b,c),BETA) for u in (0,1))
        assert w[0][0]*w[x][y]*CLAUSE_SCALE <= z <= 2*w[0][0]*w[x][y]*(CLAUSE_SCALE+EXCESS)
        work += 1
    yes = ((1,2,3),)*8
    no = tuple(tuple((1-2*((a >> i)&1))*(i+1) for i in range(3)) for a in range(8))
    old = []
    for rows in (yes,no):
        minimum = min(sum(not any(bool((x >> (abs(v)-1)) & 1) == (v>0) for v in row)
                          for row in rows) for x in range(8))
        s = MostlyInactiveGuard(rows,3,(1 << 11)-1)
        assert not s.cross and s.independent_mass() == literal_trace(rows,3,BETA,guard_word=(1 << 11)-1)[0]
        old.append((minimum,s.independent_mass().bit_length()))
    assert [v for v,_ in old] == [0,1]
    core = ((1,2,3),(-1,-2,-3))
    source = MostlyInactiveGuard(core, 3, 31)
    source_sites = [v-1 for group in source.native.parent.copies[1:4] for v in group]
    comparisons = 0
    rng = Random(11733)
    for amount in (1, 3):
        padded,n,h,selected = append_inactive_path(core,3,amount)
        full = MostlyInactiveGuard(padded,n,h)
        target_sites = [v-1 for j in range(1,4) for v in full.native.parent.copies[j][:3]]
        assert len(full.native.parent.copies[selected]) == 4 and len(padded)==len(core)+amount
        fixed = set(target_sites)
        order = sorted(set(full.fiber.graph)-fixed)
        ratios = []
        for _ in range(18):
            raw = rng.getrandbits(len(source_sites))
            pins = scatter(target_sites,raw)
            tabs = [pin_table(t,fixed,pins) for t in full.fiber.tables]
            extended = Elimination(tabs,order).integer_lower
            original = outer_weight(source, scatter(source_sites,raw))
            ratios.append(Fraction(extended,original))
            comparisons += 1
        assert max(ratios)*CLAUSE_SCALE <= min(ratios)*2*(CLAUSE_SCALE+EXCESS)
        complete_records(full,1,rng)
    return len(traces),work,old,comparisons


if __name__ == "__main__":
    print("all literal outer atoms, clamped partitions and full matching draws",small_clamps(),flush=True)
    print("forced positive dependency maps and complete heat-bath tables",positive_dependencies(),flush=True)
    print("extensive active grid cells and residual active native draws",active_blocks(),flush=True)
    print("inserted wire ratios, signed inactive splice sums and all-one YES/NO clamps",padding_control(),flush=True)
