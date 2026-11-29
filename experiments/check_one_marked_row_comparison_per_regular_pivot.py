"""Check the fixed tag schedule, signed-pool exponents, arbitrary preimages and microscopic decoding."""

from collections import Counter
from fractions import Fraction as F
from random import Random

from check_imperfect_whole_star_fibers import cyclic_cells, window_banks
from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import literal_score, transformed
from conditional_implication_moments import solve_gf2
from exact_exterior_sign_balance_on_the_complete_pivot_reduction import BASE_ERROR, DEGREE, REPAIR, log_bounds
from exterior_pair_waves_before_pivot_repair import role_rows
from high_girth_tables_for_balanced_pivot_sources import ordinary_rows
from one_marked_row_comparison_at_every_lifted_pivot import (
    MarkedComparisons, exterior_pair, native_profile_word, rename_marks, row_marks,
)
from regular_socket_lifts_of_balanced_pivot_rows import SocketLift
from shared_quantum_phases import homogeneous_kernel, linear_combination


def rates():
    log_two = log_bounds(F(2))[1]
    entropy = 60*log_two/DEGREE
    deterministic = F(99,20000)**2/2-entropy
    memoryless = 2*F(3,1000)**2-entropy
    least = 2**16*DEGREE
    assert deterministic > F(6,10**7) and memoryless > F(6,10**6)
    assert F(225, least)+F(99,20000)+4*REPAIR < F(1,200)
    assert (1+F(225,least))/4+F(1,200) < F(137,440)
    z = F(199,201)
    error = BASE_ERROR+F(225,least)
    mgf = (1+z)/2+(1-z)*error
    exponent = (F(199,400)+F(1,10**12))*log_bounds(z)[0] - log_bounds(mgf)[1] - entropy
    assert error < F(1,10**8) and exponent > F(85,10**8)
    return float(deterministic), float(memoryless), float(exponent)


def frequencies():
    worst = F(0)
    tested = 0
    for length in (1, 15, 224, 225, 226, 601, 1079):
        for start in range(225):
            counts = Counter((start+i)%225 for i in range(length))
            tv = sum(abs(F(counts[k],length)-F(1,225)) for k in range(225))/2
            assert tv <= F(225,length)
            assert max(counts.values()) <= (length+224)//225
            worst = max(tv, worst)
            tested += 1
    return tested, float(worst)


def coefficients():
    sites = list(range(1,62))
    active, passive = window_banks(sites, 0, 14)
    base = [active+passive, [-v for v in active+passive]]
    # With one clone per type every exterior word is coherent, and all 225 pairs recur equally.
    lift = SocketLift(base, 225, 450, by_sign=True, rng=Random(3880))
    rows = ordinary_rows(list(lift.materialize()))
    tagged = MarkedComparisons(rows, row_marks(rows, compiled=True))
    table = Counter()
    for i in range(tagged.sampler.pair_count):
        mask, offset = tagged.sampler.equation(i)
        table[mask] += (-1)**offset
    sampled = Counter()
    for mask, offset in tagged.probes.values():
        sampled[mask] += 225*(-1)**offset
    assert dict(table) == dict(sampled)
    # A genuine matched layout with several clones changes its literal supports at a legal switch.
    mixed = SocketLift(base, 225, 90, by_sign=True, rng=Random(3512))
    before = ordinary_rows(list(mixed.materialize()))
    checks0 = MarkedComparisons(before, row_marks(before, compiled=True))
    selected = (0, 0)
    other = next(q for q in mixed.groups[base[0][0]] if mixed.edge(q)[0] != mixed.edge(selected)[0]
                 and mixed.edge(q)[1] != mixed.edge(selected)[1])
    mixed.swap(selected, other)
    after = ordinary_rows(list(mixed.materialize()))
    checks1 = MarkedComparisons(after, row_marks(after, compiled=True))
    assert 1 <= sum(a != b for a, b in zip(checks0.ordered, checks1.ordered)) <= 2
    rng = Random(329998)
    for _ in range(64):
        by_type = {v: rng.randrange(2) for v in mixed.clouds}
        word = {name: by_type[v] for v, cloud in mixed.clouds.items() for name in cloud}
        left, right = checks0.profile(word), checks1.profile(word)
        assert list(left.values()) == list(right.values())
        packed = sum(word[v]<<i for i, v in enumerate(checks1.sampler.names))
        assert F(sum(right.values()),len(right)) == checks1.sampler.score(packed).pair_error
    return len(table), tagged.sampler.pair_count, len(checks1.ordered), 64


def false_tags():
    rows = cyclic_cells(67, 14)
    groups = role_rows(rows)
    adversarial = {}
    for p, star in groups.items():
        # At the constant zero word the parity offsets themselves are the requested bits.
        for a in star:
            if a[0] > 0:
                hit = next((b for b in star if b[0] < 0 and
                            (sum(v<0 for v in a)-sum(v<0 for v in b))%2 == 0), None)
                if hit:
                    adversarial[p] = exterior_pair(a), exterior_pair(hit)
                    break
    model = MarkedComparisons(rows, adversarial)
    answer = model.decode(dict.fromkeys(groups, 0))
    assert answer.errors == 14*67 and 32*answer.errors > 3*len(rows)
    return len(groups), answer.errors


def free_preimages():
    n = 101
    rows = cyclic_cells(n, 14, repeats=3, disputed=True)
    groups = role_rows(rows)
    held = {12, 25, 49, 72}
    rng = Random(62094)
    marks = {}
    for p, star in groups.items():
        options = [[exterior_pair(row) for row in star if (row[0]<0)==sign and
                    not held.intersection(exterior_pair(row))] for sign in (False, True)]
        marks[p] = tuple(rng.choice(side) for side in options)
    model = MarkedComparisons(rows, marks)
    planted = {v: (v-1)%2 for v in model.sampler.names}
    errors = model.profile(planted)
    particular = solve_gf2((mask, offset^errors[p]) for p, (mask, offset) in model.probes.items())
    kernel = homogeneous_kernel(n, [m for m, _ in model.ordered])
    assert len(kernel) == len(held)+1
    scores = []
    for i in range(1 << len(kernel)):
        answer = model.sampler.score(particular^linear_combination(kernel, i))
        assert model.profile(answer.word) == errors and literal_score(rows, answer.word) == answer.errors
        assert 32*answer.errors < 3*len(rows)
        scores.append(answer.errors)
    return len(kernel), sum(errors.values()), len(scores), max(scores)


def native():
    n = 61
    rows = cyclic_cells(n, 14, repeats=3, disputed=True)
    rng = Random(76121)
    marks = row_marks(rows, rng=rng)
    model = MarkedComparisons(rows, marks)
    plant = {v: (v-1)%2 for v in model.sampler.names}
    errors = model.profile(plant)
    expected = model.decode(errors).errors
    assert 32*expected < 3*len(rows)
    result = []
    for decorated in (False, True):
        _, _, blocks = print_native(rows, decorated)
        received, gauge = transformed([row for block in blocks for row in block], rng)
        named = rename_marks(marks, gauge)
        gaps = {abs(gauge[p]): value for p, value in errors.items()}
        word, cost = native_profile_word(received, named, gaps)
        assert literal_score(received, word) == cost and 32*cost < 3*len(rows)
        result.append((len(received), cost))
    return len(marks), sum(errors.values()), result


if __name__ == "__main__":
    print("Uniform schedule, received random tags and NO tail exponents", rates())
    print("Finite cyclic frequency bounds and maximum variation", frequencies())
    print("All-word coefficients, full comparisons, matched tags and coherent switch tests", coefficients())
    print("Deliberately misleading exact tags and returned original loss", false_tags())
    print("Nullity, target errors, checked preimages and maximum loss", free_preimages())
    print("Marked pivots, target errors and named native scores", native())
