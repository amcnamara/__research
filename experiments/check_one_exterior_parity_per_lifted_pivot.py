"""Check the reduced parity gap, exact fiber solver, and both microscopic word constructors."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, permutations, product
from random import Random

from check_even_exterior_marks_before_copy_smoothing import prototypes
from check_pivots_from_received_row_parities import labelled
from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import literal_score, transformed
from conditional_implication_moments import solve_gf2
from exact_exterior_sign_balance_on_the_complete_pivot_reduction import BASE_ERROR, DEGREE, log_bounds
from high_girth_tables_for_balanced_pivot_sources import optimal_word, ordinary_rows
from one_exterior_parity_per_lifted_pivot import StarChecks, native_word


def check_rate():
    goal, tilt = F(199, 400) + F(1, 10**12), F(199, 201)
    mgf = (1 + tilt) / 2 + BASE_ERROR * (1 - tilt)
    zlo, zhi = log_bounds(tilt)
    mlo, mhi = log_bounds(mgf)
    two_lo, two_hi = log_bounds(F(2))
    low = goal * zlo - mhi - 60 * two_hi / DEGREE
    high = goal * zhi - mlo - 60 * two_lo / DEGREE
    assert F(854825, 10**12) < low <= high < F(854826, 10**12)
    assert goal - 2 * BASE_ERROR > F(199, 400)
    return float(low), float(high)


def small_fibers():
    rng = Random(6209)
    assignments = 0
    decisions = Counter()
    for _ in range(12):
        rows = []
        for p, (a, b) in enumerate(product(combinations(range(1, 4), 2),
                                           combinations(range(4, 7), 2)), 10):
            a, b = [tuple(v if rng.randrange(2) else -v for v in side) for side in (a, b)]
            rows.extend(((p, *a), (-p, *b)))
        model = StarChecks(rows, half=1)
        assert len(model.basis) == 4
        oracle = defaultdict(list)
        for bits in product(range(2), repeat=6):
            exterior = dict(zip(model.names, bits))
            word = optimal_word(rows, exterior)
            errs = model.errors(exterior)
            even = Counter()
            for p, a, b in rows:
                truth = sum(word[abs(v)] ^ (v < 0) for v in (p, a, b))
                even[abs(p)] += int(truth % 2 == 0)
            assert all(errs[p] == k % 2 for p, k in even.items())
            key = tuple(errs[p] for p in sorted(model.masks))
            oracle[key].append(literal_score(rows, word))
            assignments += 1
        assert len(oracle) == 16 and all(len(losses) == 4 for losses in oracle.values())
        for key, losses in oracle.items():
            errors = dict(zip(sorted(model.masks), key))
            for observed in (errors, {p: errors[p] for p in model.basis}):
                answer = model.perfect_word(observed)
                assert (answer is not None) == (min(losses) == 0)
                if answer is not None:
                    assert model.errors(answer) == errors and literal_score(rows, answer) == 0
                decisions[answer is not None] += 1
        bad = dict(zip(sorted(model.masks), next(iter(oracle))))
        # Changing a dependent check alone leaves the basis unchanged.
        dependent = next(p for p in bad if p not in model.basis)
        bad[dependent] ^= 1
        assert model.perfect_word(bad) is None
    assert all(decisions[b] for b in (True, False))
    return assignments, dict(decisions)


def round_robin(offset, group):
    return [(group[(offset + i) % 31], group[(offset - i) % 31]) for i in range(1, 16)]


def triangle_matchings(omitted, group):
    slots = [v for i, v in enumerate(group) if i != omitted]
    a, b, c, d = slots[:4]
    tail = list(zip(slots[4::2], slots[5::2]))
    return [[*first, *tail] for first in (((a, b), (c, d)), ((a, c), (b, d)), ((a, d), (b, c)))]


def oriented_star(active, other, flip_a, flip_b):
    signs = []
    for a, b in active:
        signs.extend((a * flip_a, -b * flip_a))
    for a, b in other:
        signs.extend((a * flip_b, b * flip_b))
    return signs


def omissions_with_one_basis_error():
    """A perfectly feasible fiber, with nonzero minimum error against the printed target."""
    left, right = tuple(range(1, 32)), tuple(range(32, 63))
    stars = []
    for i in range(31):
        for j in (i, (i + 1) % 31):
            star = oriented_star(round_robin(i, left), round_robin(j, right), 1, 1)
            if i == j == 0:
                star[-1] *= -1
            stars.extend((star, [-v for v in star]))
    for active, other in ((left, right), (right, left)):
        for i in range(31):
            for matching in triangle_matchings(i, other):
                for flip_a, flip_b in product((-1, 1), repeat=2):
                    stars.append(oriented_star(round_robin(i, active), matching, flip_a, flip_b))
    return ordinary_rows(tuple(enumerate(stars)))


def full_width():
    rows = omissions_with_one_basis_error()
    model = StarChecks(rows)
    assert len(model.names) == 62 and len(model.basis) == 60 and len(model.model.sites) == 2
    occurrences = Counter(v for _, a, b in rows for v in (a, b))
    assert set(occurrences.values()) == {420}
    target = dict.fromkeys(model.model.pivots, 0)
    exterior = dict.fromkeys(model.names, 0)
    errors = model.errors(exterior)
    assert sum(errors.values()) == 2 and sum(errors[p] for p in model.basis) == 1
    assert solve_gf2((mask, model.target[p]) for p, mask in model.masks.items()) is None
    assert model.perfect_word(target) is None and model.sparse_word(0) is None
    for word in (model.perfect_word(errors), model.sparse_word(1)):
        assert word is not None and literal_score(rows, word) == 0 and model.errors(word) == errors
    for name in model.names:
        alternative = model.errors(exterior | {name: 1})
        assert model.perfect_word(alternative) is None
    rng = Random(54009)
    physical = []
    for decorated in (False, True):
        _, _, blocks = print_native(rows, decorated)
        received, gauge = transformed([r for block in blocks for r in block], rng)
        del blocks
        observed = {abs(gauge[p]): bit for p, bit in errors.items()}
        word = native_word(received, errors=observed)
        assert word is not None and literal_score(received, word) == 0
        if decorated:
            word = native_word(received, max_errors=1)
            assert word is not None and literal_score(received, word) == 0
        physical.append(len(received))
    return len(rows), len(errors), len(model.basis), sum(errors.values()), physical


def folded_target():
    groups = prototypes()
    stars = [(a + (i, j), b + (k, l)) for a, b in product(groups[0] + groups[1], groups[2] + groups[3])
             for i, j, k, l in permutations(range(5), 4)]
    rows, _ = labelled(stars)
    model = StarChecks(rows, half=1)
    assert len(model.model.sites) == 4 and model.perfect_word(dict.fromkeys(model.masks, 0)) is None
    assert solve_gf2((mask, model.target[p]) for p, mask in model.masks.items()) is None
    return len(rows), len(model.basis)


if __name__ == "__main__":
    print("Rational post-entropy rate interval", check_rate())
    print("Exhaustive exterior words and perfect/impossible fiber decisions", small_fibers())
    print("Folded miniature, rows and independent checks with inconsistent target", folded_target())
    print("Full-width rows, pivots, independent checks, honest discrepancies and native rows", full_width())
