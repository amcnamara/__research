"""Exact literal, fault, partition, gate-fiber and microscopic projection checks."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import cache
from itertools import combinations, product
from math import prod
from random import Random

from affine_matching_lists_in_one_native_print import AffineMatchingPrint
from check_sat_loss_at_five_row_junctions import literal_masks, loss, print_native
from flat_literal_corners_on_matching_gates import FlatMatchingCircuitLift
from native_collision_penalties import parity_orbit
from winding_at_signed_five_row_junctions import COLD, TRIPLES, difference_weights, helper_weights, thermal_table


def row_masks(rows):
    return [(positive | negative, negative) for positive, negative in literal_masks(rows)]


def source_histogram(masks, word):
    counts = [0]*4
    for scope, negative in masks:
        counts[((word & scope) ^ negative).bit_count()] += 1
    return counts


def errors(masks, word):
    return sum(int(((word & scope) ^ negative).bit_count() % 2 == 0) << i
               for i, (scope, negative) in enumerate(masks))


def flag_word(plan, word):
    return sum((rhs ^ ((word & scope).bit_count() & 1)) << i
               for i, (scope, rhs) in enumerate(check_masks(plan)))


@cache
def check_masks(plan):
    return [(sum(1 << (v-1) for v in sites), rhs) for sites, rhs in plan.checks]


def pack(values):
    return sum(bit << (v-1) for v, bit in values.items())


def four_spin_controls():
    count = 0
    for decorated in (False, True):
        h = thermal_table(decorated)
        hi, lo = h[1]**3*h[3], h[0]*h[2]**3
        assert lo*(1 << 252) < hi
        for b in (1, 2):
            for rhs in (0, 1):
                scopes = ((1, 2, 5), (3, 4, 5))
                rows = list(parity_orbit(scopes[0], 0)) + list(parity_orbit(scopes[1], rhs))
                masks = row_masks(rows)
                for x in range(16):
                    summed = sum(prod(v**(n*b) for v, n in zip(h, source_histogram(masks, x | w << 4)))
                                 for w in (0, 1))
                    assert summed == (hi**(2*b)+lo**(2*b) if x.bit_count() % 2 == rhs else 2*(hi*lo)**b)
                    count += 1
    return count


def small_absolute():
    # All lists on these disjoint toy triples are realizable. Supply their even plane.
    # This checks the balancing and fault algebra independently of flat-gate hypotheses.
    base = ((-1, 2, 3), (4, -5, 6), (-7, -8, 9))
    plan = AffineMatchingPrint(base, 0, [5, 6])
    assert [end-start for start, end, _, _ in plan.chains] == [2, 2, 3]
    rows, base_masks = tuple(plan.rows()), row_masks(base)
    masks = row_masks(rows)
    assert len(rows) == plan.row_count == 52 and plan.anchor == 16
    weight_counts, joint = Counter(), defaultdict(Counter)
    for word in range(1 << (plan.anchor-1)):
        flags = flag_word(plan, word)
        k = flags.bit_count()
        expected = (3+k, 9+3*(7-k), 9+3*k, 3+7-k)
        assert tuple(source_histogram(masks, word)) == expected
        weight_counts[flags] += 1
        selector = word >> 9 & 3
        joint[selector, errors(base_masks, word)][k] += 1
    assert set(weight_counts.values()) == {1 << plan.kernel_dimension}
    assert len(weight_counts) == 1 << len(plan.checks)
    rng = Random(9311)
    for selector, f in product(range(4), range(128)):
        word = pack(plan.fill(f, selector, rng.getrandbits(9)))
        assert flag_word(plan, word) == f and word >> 9 & 3 == selector
    for decorated, t in product((False, True), (F(1, 2), COLD)):
        h = thermal_table(decorated, t)
        orbit, high, q = plan.factors(decorated, t)
        observed = [3, 9+21, 9, 3+7]
        weights = []
        for k in range(8):
            direct = prod(v**n for v, n in zip(h, observed))
            assert direct == orbit**3 * high**7 * q**k
            weights.append(direct)
            observed = [observed[0]+1, observed[1]-3, observed[2]+3, observed[3]-1]
        absolute = (1 << 53)*sum(count*weights[f.bit_count()] for f, count in weight_counts.items())
        assert absolute == plan.partition(decorated, t)
        chart = {(z, e): sum(n*q**j for j, n in counts.items()) for (z, e), counts in joint.items()}
        beta = (1-q)/(1+q)
        member_mass = (1+beta**7)/2
        for (z, e), value in chart.items():
            exact = 1 << (len(plan.old_names)-plan.raw_rank)
            for i, (start, end, form, _) in zip(plan.row_indices, plan.chains):
                wrong = (e >> i & 1) ^ ((z & form).bit_count() & 1)
                length = end-start
                exact *= ((1+q)**length + (-1)**wrong*(1-q)**length)/2
            assert value == exact
        assert len({sum(chart[z, e] for e in range(8)) for z in range(4)}) == 1
        by_list = [sum(chart[z, e] for z in range(4)) for e in range(8)]
        assert len({by_list[e] for e in (0,3,5,6)}) == 1
        assert 4*by_list[0] == member_mass*sum(by_list)
        assert member_mass >= 1/(1+q)**7
    return plan, len(weight_counts), sum(weight_counts.values())


@cache
def block_masks(decorated):
    _, _, blocks = print_native([(1,2,3)], decorated)
    return literal_masks(blocks[0])


@cache
def native_trace(decorated, t, truth, root, private):
    score = loss(block_masks(decorated), truth | root << 3 | private << 4)
    letters = tuple(truth >> i & 1 for i in range(3))
    previous, cursor, mass, differences = root, 0, F(1,2), []
    for bit in letters:
        nxt, right, helper = (private >> (cursor+i) & 1 for i in range(3))
        difference = previous ^ nxt
        differences.append(difference)
        table = helper_weights(bit, difference, t)
        mass *= table[2*right+helper] / sum(table)
        cursor += 3
        if decorated:
            mark = private >> cursor & 1
            choices = [t**(previous == nxt == y) for y in (0,1)]
            mass *= choices[mark] / sum(choices)
            cursor += 1
        previous = nxt
    weights = difference_weights(letters, t, decorated)
    mass *= weights[TRIPLES.index(tuple(differences))] / sum(weights)
    assert mass*(2*thermal_table(decorated, t)[sum(letters)]) == t**score
    return score, mass


def check_draw(plan, decorated, t, rng, *, absolute=False):
    rows = tuple(plan.rows())
    full = plan.draw(decorated, rng, t)
    old = plan.project(full, decorated)
    size = 13 if decorated else 10
    old_anchor = plan.old_names[-1]+1
    root = full[plan.anchor]
    assert old[old_anchor] == root and len(full) == len(plan.old_names) + len(plan.selectors) + sum(
        b-a-1 for a,b,_,_ in plan.chains) + 1 + size*len(rows)
    assert len(old) == len(plan.old_names)+1+size*len(plan.base)
    source = {v: bit for v, bit in full.items() if v < plan.anchor}
    f = flag_word(plan, pack(source))
    mass, total_loss = F(1, 2), 0
    for j, row in enumerate(rows):
        truth = sum((source[abs(v)] ^ (v < 0)) << i for i,v in enumerate(row))
        offset = plan.anchor + 1 + size*j
        private = sum(full[offset+i] << i for i in range(size))
        score, local = native_trace(decorated, t, truth, root, private)
        total_loss += score
        if j < len(plan.base):
            old_offset = old_anchor+1+size*j
            assert all(old[old_offset+i] == full[offset+i] for i in range(size))
        if absolute:
            mass *= local
    if absolute:
        q = plan.factors(decorated, t)[2]
        mass *= q**f.bit_count() / ((1 << plan.kernel_dimension)*(1+q)**len(plan.checks))
        assert mass * plan.partition(decorated, t) == t**total_loss
    return source, len(rows)*len(block_masks(decorated))


def tautologies(size):
    lift = FlatMatchingCircuitLift([(j+1, 0, 0, 0) for j in range(size)])
    def mark(word):
        values = {j+1: word >> j & 1 for j in range(size)} | {0: 0}
        return sum(1 << i for i in lift.matching(values))
    return tuple(lift.signed_rows()), mark


def gate_tests(rng):
    stats = Counter()
    for dimension in (1, 2, 4, 8, 16):
        base, mark = tautologies(dimension)
        origin = mark(0)
        # An invertible dense recoding of the entire family.
        directions = [origin ^ mark((1 << (i+1))-1) for i in range(dimension)]
        compact = AffineMatchingPrint(base, origin, directions)
        assert not compact.uses_selectors and not compact.selectors
        assert compact.raw_rank == 310*dimension and len(compact.checks) == 309*dimension
        assert compact.repeats == 1 and compact.row_count == 15572*dimension
        if dimension == 1:
            calibrated = AffineMatchingPrint(base, origin, directions, precision_bits=756)
            assert calibrated.repeats == 4 and calibrated.row_count == 19280
            assert 3*compact.row_count < 32*len(base) < 3*calibrated.row_count
        if dimension < 16:
            assert len({mark(i) for i in range(1 << dimension)}) == 1 << dimension
        stats['complete rank certificates'] += 1
        if dimension > 1:
            even = [origin ^ mark((1 << i) | (1 << (dimension-1))) for i in range(dimension-1)]
            sub = AffineMatchingPrint(base, origin, even)
            assert sub.uses_selectors and len(sub.selectors) == dimension-1
            assert max(b-a for a,b,_,_ in sub.chains) == dimension
            try:
                AffineMatchingPrint(base, origin, even, mode="constants")
            except ValueError as exc:
                assert "additional lists" in str(exc)
            else:
                raise AssertionError("constant coordinates accepted the extra odd lists")
            stats['detected proper even subfamilies'] += 1
        if dimension <= 4:
            masks = row_masks(base)
            plans = [compact, AffineMatchingPrint(base, origin, directions, mode="selector")]
            if dimension > 1:
                plans.append(sub)
            for index, p in enumerate(plans):
                allowed = {mark(i) for i in range(1 << dimension) if index < 2 or i.bit_count() % 2 == 0}
                for z in range(1 << len(p.selectors)):
                    word = pack(p.fill(0, z, rng.getrandbits(len(p.old_names))))
                    assert errors(masks, word) in allowed and flag_word(p, word) == 0
                    assert source_histogram(masks, word) == [dimension*c for c in (4,1332,12,444)]
                    stats['original flat words'] += 1
                for _ in range(5):
                    flags = rng.getrandbits(len(p.checks))
                    word = pack(p.fill(flags, rng.getrandbits(len(p.selectors)), rng.getrandbits(len(p.old_names))))
                    assert flag_word(p, word) == flags
                    stats['gate flag vectors replayed'] += 1
                if dimension == 1:
                    for decorated in (False, True):
                        source, count = check_draw(p, decorated, COLD, rng)
                        assert errors(masks, pack(source)) in allowed
                        stats['native gate rows scored'] += count
                        stats['full cold gate outputs'] += 1
    # The four AND lists themselves do not form an affine plane. All six lines are maximal.
    lift = FlatMatchingCircuitLift([(1,2,3,0)])
    lists = [sum(1 << i for i in lift.matching({0:0,1:x,2:y,3:x*y})) for x,y in product(range(2),repeat=2)]
    assert lists[0]^lists[1]^lists[2]^lists[3]
    for a,b in combinations(lists, 2):
        line = AffineMatchingPrint(lift.signed_rows(), a, [b^a])
        assert not line.uses_selectors
        stats['maximal proper AND lines'] += 1
    return dict(stats)


def reject_bad_inputs():
    cases = [(((1,2,3),(1,4,5)), 0, (1,2), "incident"),
             (((1,2,3),(1,2,3)), 0, (1,), "realization"),
             (((1,2,3),), 0, (1,1), "injective"),
             (((1,2,3),), 2, (), "outside")]
    for rows, origin, basis, reason in cases:
        try:
            AffineMatchingPrint(rows, origin, basis)
        except ValueError as exc:
            assert reason in str(exc)
        else:
            raise AssertionError(reason)


def boundary_controls(rng):
    base = ((-4, 9, 12),)
    free = AffineMatchingPrint(base, 1, (1,))
    assert not free.checks and free.row_count == 8 and free.kernel_dimension == 3
    fixed = AffineMatchingPrint(base, 1, precision_bits=504)
    assert fixed.repeats == 3 and fixed.row_count == 20 and fixed.kernel_dimension == 2
    for plan in (free, fixed):
        for dec in (False, True):
            check_draw(plan, dec, F(1, 2), rng, absolute=True)
    return free.row_count, fixed.row_count


if __name__ == "__main__":
    rng = Random(41947)
    print("Exact literal four-spin contractions", four_spin_controls(), flush=True)
    toy, flag_count, words = small_absolute()
    print("Joint independent fault words and enumerated raw/selector/mediator assignments", flag_count, words, flush=True)
    count = sum(check_draw(toy, dec, t, rng, absolute=True)[1] for dec, t in
                product((False, True), (COLD, F(1,2), F(3,4))) for _ in range(2))
    print("Twelve exact full atom scores against the absolute partition, native clauses", count, flush=True)
    print("Flat matching gate controls", gate_tests(rng), flush=True)
    print("Sparse-name free and three-repetition absolute partitions", boundary_controls(rng), flush=True)
    reject_bad_inputs()
