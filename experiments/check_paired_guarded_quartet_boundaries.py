"""Check paired guarded boundaries against literal clauses, spacer colors, and full transfers."""

from decimal import Decimal as D, MAX_EMAX, MIN_EMIN, ROUND_CEILING, ROUND_FLOOR, localcontext
from fractions import Fraction as F
from itertools import product
from math import prod
from random import Random

from affine_path_uniform_filter import guarded
from check_affine_physical_xor_path import literal_syndrome_masses, literal_weight, scattered
from check_guarded_quartet_physical_path import ReferenceControl
from contracting_open_xor_spacers import COLOR_RATE, left_law, open_probability
from guarded_quartet_physical_path import (
    BITS, Cell, PacketChart, PacketCode, PhysicalPacketPath, alternating_rows,
    boundary_word, quartet_code, recognize_quartet, scatter, sites,
)
from interior_selector_marginal import private, trace_chain
from literal_guarded_quartet_transfer import fixture
from reading_one_affine_path_syndrome import evidence, loss, syndrome_word
from xor_output_parity_path import ParityPath, ParityStage


def packet_weight(odds, switch, false_pairs):
    e = odds**4
    a = (1+e)/2
    if switch:
        return 16*(a**false_pairs+e**false_pairs*a**(4-false_pairs))
    return 32*a**false_pairs


def guard_tables(rng):
    costs = (1, 1, 2, 0)
    reconstructed = tables = prefixes = 0
    for n in (8, 16):
        k, r = 455*n//8, n//8
        native = guarded(alternating_rows(n), 2*n, r)
        order = list(range(k))
        rng.shuffle(order)
        matrix = [(sum(1 << order[j] for j in sites(mask)), b) for mask, b in evidence(native)]
        matrix += [(a ^ d, b ^ e) for (a, b), (d, e) in zip(matrix[:24], matrix[1:25])]
        rng.shuffle(matrix)
        code = recognize_quartet(tuple(reversed(order)), matrix)
        assert code.joint_cells == set(range(0, n, 2))
        for _ in range(64):
            assignment = rng.getrandbits(6*n+1)
            local = syndrome_word(native, assignment)
            y, shared, packets = code.decode(scatter(local, order))
            assert y == (assignment >> (2*n)) & 1
            assert shared == {i: (assignment >> (n+i)) & 1 for i in range(n)}
            assert local.bit_count() == 3*len(native)+4*loss(native, assignment)
            assert all(packets[i] in cell.patterns[y][boundary_word(cell, shared)] for i, cell in enumerate(code.cells))
            reconstructed += 1
        for odds in ((F(1, 5), F(1, 12)), (F(1, 2**89), F(1, 2**94))):
            path = ReferenceControl(code, odds)
            for b, y in product(BITS, repeat=2):
                ratio = odds[b]
                weights = [packet_weight(ratio, y, c) for c in costs]
                for i, cell in enumerate(code.cells):
                    for z in range(4):
                        literal = sum(ratio**w.bit_count() for w in cell.patterns[y][z])
                        assert literal == ratio**24*(weights[z] if i % 2 == 0 else weights[0])
                        tables += 1
                base = (path.free_reference[b]*(1+ratio)**(-k)*ratio**(3*len(native)+4*r*(1-y))
                        *weights[0]**(n//2))
                values = {i: rng.randrange(2) for i in range(n)}
                for size in (0, 1, 2, n//2+1, n):
                    pins = {i: values[i] for i in range(size)}
                    expected = base
                    for group in code.root_groups:
                        allowed = [z for z in range(4)
                                   if all(v not in pins or pins[v] == (z >> j) & 1 for j, v in enumerate(group))]
                        expected *= sum(weights[z] for z in allowed)
                    chart = PacketChart(path, b, y, pins, {})
                    assert chart.reference == expected
                    assert all(sum(w for _, w in table) == 1 for table in chart.root_tables.values())
                    prefixes += 1
                fixed = {}
                for i, cell in enumerate(code.cells):
                    options = cell.patterns[y][boundary_word(cell, values)]
                    fixed[i] = rng.choice(options)
                    expected *= ratio**fixed[i].bit_count()/sum(ratio**w.bit_count() for w in options)
                    assert PacketChart(path, b, y, values, fixed).reference == expected
                    prefixes += 1
    return reconstructed, tables, prefixes


def colors():
    verified = wraps = impossible = 0
    for length in range(1, 7):
        for control in product(BITS, repeat=length):
            probe = sum(control) % length
            demand = (2*probe+1) % length
            rows = [[sum(row) for row in private(c, j == probe)] for j, c in enumerate(control)]
            laws = [left_law(c, j == probe) for j, c in enumerate(control)]
            assert all(max(law) <= COLOR_RATE for law in laws)
            for mask in range(1 << length):
                opened = {j for j in range(length) if mask >> j & 1}
                matrices = []
                for j, c in enumerate(control):
                    def factor(x, y):
                        if j not in opened:
                            return 3
                        if not c:
                            return 1
                        return 3*int((x-y-int(j == demand)) % 3 == 0)
                    matrices.append([[rows[j][x]*factor(x, y) for y in range(3)] for x in range(3)])
                direct = F(trace_chain(matrices), 3**length*prod(map(sum, rows)))
                assert direct == open_probability(control, laws, opened, length, demand) <= COLOR_RATE**len(opened)
                wraps += bool(length > 2 and 0 in opened and length-1 in opened and control[0] and control[-1])
                impossible += int(not direct)
                verified += 1
    return verified, wraps, impossible


def neighborhoods():
    strength_cases = scope_cases = 0
    for coupling in range(3, 1025):
        denom = 102400*(F(63, 8)*coupling+F(9, 2))
        rate = (F(1204+560*120, 2**96)
                +COLOR_RATE*(8072+max(2016, 32*coupling+1010+F(1, 48))+560*1008)/denom)
        vacancy = (F(168*120, 2**96)+COLOR_RATE*168*1008/denom)/(1-4*rate)
        assert rate < F(79802, 10**6) and vacancy < F(34548, 10**6)
        strength_cases += 1
    for n in (8, 16, 24):
        code = quartet_code(tuple(range(455*n//8)), True)
        factors = [{code.root_group[v] for v in cell.roots} for cell in code.cells]
        nearby = [{j for j, other in enumerate(factors) if uses & other} for uses in factors]
        assert max(map(len, nearby)) == 5 and max(len(a | b) for a, b in product(nearby, repeat=2)) <= 10
        assert all(len(nearby[i]) == 3 for i in code.joint_cells)
        scope_cases += n*n
    # The same four bounds apply to every convex mixture of physical conditional tables.
    u0, u1, v0, v1, keep = F(198, 100), F(214, 100), F(49, 100), F(51, 100), F(19, 20)
    assert keep/(2+u1+v1) > F(1, 5) and keep*u0/(2+u0+v1) > F(2, 5)
    assert 1/(keep*(2+u0+v0)) < F(1, 4) and v1/(keep*(2+u0+v1)) < F(1, 8)
    assert F(18, 1600) > F(99, 10000)
    return strength_cases, scope_cases


def microscopic(rng):
    body, rows, chunks = scattered()
    masses = literal_syndrome_masses(body, rows, chunks)
    stage = ParityStage(body.stage, {}, 2)
    local = ParityPath(body, stage)
    edges = stage.scopes[:3]
    clamped = [ParityStage(body.stage, {edge: (w >> i) & 1 for i, edge in enumerate(edges)}, 2)
               for w in range(8)]
    cell = Cell((0, 1), (0, 1), (((0,), (3,), (2,), (1,)), ((2,), (0,), (1,), (3,))))
    code = PacketCode(3, ({2: 1}, {2: 0}), (cell,), (0,))
    path = PhysicalPacketPath(local, code)
    total = sum(masses)
    lo, hi = path.count_interval(F(1, 10))
    assert lo <= total <= hi <= F(11, 10)*lo
    activity = pins = births = draws = atoms = 0
    for b, y in product(BITS, repeat=2):
        part = list(code.full_words(y))
        for root_pins in ({}, {0: 1}, {0: 0, 1: 1}):
            words = [w for w in part if root_pins.items() <= code.decode(w)[1].items()]
            scalar = {w: clamped[w].reference(b) for w in words}
            chart = PacketChart(path, b, y, root_pins, {})
            assert sum(scalar.values()) == chart.reference
            pins += 1
            for marked in ((1,), (27,), (84,), (1, 2), (27, 28), (1, len(rows))):
                marks = frozenset(marked)
                literal = sum(v*clamped[w].activity(b, marks) for w, v in scalar.items())/chart.reference
                assert chart.activity(marks) == literal <= (stage.theta*COLOR_RATE)**len(marks)
                assert isinstance(chart.thin(marks, rng), bool)
                activity += 1
                births += 1
        lo, hi = path.switch_probability(y, F(1, 10))
        assert lo <= F(sum(masses[w] for w in part), total) <= hi <= F(11, 10)*lo
    sampler = path.prepare_sampler()
    for _ in range(6):
        assignment, colors = sampler(rng)
        parents = tuple(assignment[v] for v in body.parent_ids)
        selectors = tuple(assignment[v] for v in body.selector_ids)
        for toggles in range(8):
            changed = dict(assignment)
            for i, gs in enumerate(stage.edge_groups):
                changed[body.work_ids[gs[0]][0]] ^= (toggles >> i) & 1
            work = tuple(tuple(changed[v] for v in ids) for ids in body.work_ids)
            raw = literal_weight(rows, stage.base, changed, colors)
            lower, upper = path.atom_probability(parents, (selectors, work, colors), F(1, 10))
            assert 0 < lower <= F(raw, total) <= upper <= F(11, 10)*lower
            atoms += 1
        draws += 1
    return pins, activity, births, draws, atoms


def full_transfer():
    lo, letters = fixture(ROUND_FLOOR, alternating=True)
    hi, again = fixture(ROUND_CEILING, alternating=True)
    assert letters == again == 41359860001
    sectors = tuple(product(BITS, repeat=2))
    with localcontext() as ctx:
        ctx.prec, ctx.Emax, ctx.Emin = 80, MAX_EMAX, MIN_EMIN
        for b, y, closed in product(BITS, BITS, (False, True)):
            key = b, y, closed
            ctx.rounding = ROUND_FLOOR
            lower_sum = sum(lo[key+(w,)] for w in range(256))
            ctx.rounding = ROUND_CEILING
            upper_sum = sum(hi[key+(w,)] for w in range(256))
            assert lower_sum <= hi[key] and lo[key] <= upper_sum
            assert all(0 < val <= hi[idx] < val*(1+D('1e-47')) for idx, val in lo.items() if idx[:3] == key)
        conditionals = 0
        for b, y in sectors:
            for i in (0, 2, 4, 6):
                for exterior in range(256):
                    if exterior & (3 << i):
                        continue
                    keys = [(b, y, False, exterior | (z << i)) for z in range(4)]
                    ctx.rounding = ROUND_CEILING
                    upper = sum(hi[key] for key in keys)
                    ctx.rounding = ROUND_FLOOR
                    lower = sum(lo[key] for key in keys)
                    assert lo[keys[0]]/upper > D('.2') and lo[keys[3]]/upper > D('.4')
                    ctx.rounding = ROUND_CEILING
                    assert hi[keys[1]]/lower < D('.25') and hi[keys[2]]/lower < D('.125')
                    conditionals += 1
        def mass(table, w=None):
            extra = () if w is None else (w,)
            return sum(table[(b, y, False)+extra] for b, y in sectors)
        # Round the friendly numerators down and the hostile denominators up for each endpoint.
        def cost(numerators, denominators, up):
            ctx.rounding = ROUND_FLOOR if up else ROUND_CEILING
            total = mass(denominators)
            ctx.rounding = ROUND_CEILING if up else ROUND_FLOOR
            return 256*sum((mass(numerators, w)/total)**2 for w in range(256))
        cl, ch = cost(lo, hi, False), cost(hi, lo, True)
        assert (D(100)/99)**4 < D('2.56199193448') < cl <= ch < D('2.56199193449')
        assert ch <= cl*(1+D('1e-47'))
        proposals = []
        for word in range(256):
            available = list(range(4))
            last, joint, probability = 0, False, F(1)
            while available:
                pair = available.pop(-1 if last & 1 else 0)
                z = (word >> (2*pair)) & 3
                if not joint and (last == 3 or not available):
                    probability *= F((2, 2, 1, 4)[z], 9)
                    joint = True
                else:
                    p, q = F(2+(last & 1), 5), F(1+(last >> 1), 4)
                    probability *= (p if z & 1 else 1-p)*(q if z & 2 else 1-q)
                last = z
            proposals.append(probability)
        assert sum(proposals) == 1
        ctx.rounding = ROUND_CEILING
        total_hi = mass(hi)
        ctx.rounding = ROUND_FLOOR
        adaptive_lo = sum((mass(lo, w)/total_hi)**2*p.denominator/p.numerator for w, p in enumerate(proposals))
        assert adaptive_lo > D('1.05') > (D(100)/99)**3
        unit = D('1e-13')
        return (letters, len(lo)-8, conditionals, str(cl.quantize(unit, rounding=ROUND_FLOOR)),
                str(ch.quantize(unit, rounding=ROUND_CEILING)), str(adaptive_lo.quantize(unit, rounding=ROUND_FLOOR)))


def main():
    rng = Random(380711)
    print("Recognized guard words, literal packet weights, partial-prefix masses", guard_tables(rng), flush=True)
    print("Direct trit traces, wraparound runs, inconsistent full rings", colors(), flush=True)
    print("Original strengths and paired neighborhoods", neighborhoods(), flush=True)
    print("Pinned masses, actual activities, birth coins, microscopic draws and literal scores", microscopic(rng), flush=True)
    print("Private letters, pinned masses, conditionals, fair moment bounds and adaptive moment lower bound",
          full_transfer(), flush=True)


if __name__ == '__main__':
    main()
