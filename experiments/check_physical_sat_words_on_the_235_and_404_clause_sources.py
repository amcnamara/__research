"""Test split recognition, original old objectives, and native words on two degree boundaries."""

from collections import Counter
from fractions import Fraction
from itertools import product
from random import Random

from charged_quartet_cuts_on_expanding_sat_sources import majority_word
from check_one_unmatched_aligned_cell_on_the_guarded_sat_template import split_occurrences
from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import literal_score
from closing_five_occurrence_guarded_sat_split_profiles import BASIS, dominates
from five_neighbor_sat_split_profiles_at_an_active_cap_of_four import CERTIFICATE
from forcing_four_literal_clauses_on_five_neighbor_sat_cells import FOUR, regularize_pair_requests, split_formula
from high_girth_tables_for_balanced_pivot_sources import ordinary_rows
from one_supported_opposition_triangle_per_old_clause import triangle_inventory
from signed_sat_words_from_clause_variable_splits import SplitProjectionSource, satisfy_local, split_triangle_words


# Columns of the seven-clause F'_6 in Section 5 of Zhang, Peitl and Szeider.
SEVEN = ((-1,-3,-4,-5), (-2,-4,5), (-2,-3,4), (-2,3,-5),
         (-2,3,4,5), (2,), (1,-3,-4,-5))


def seven_atom_template(extra_pairs=0):
    """Use the 22 seven-clause atoms, optionally joining extra two-short-row children."""
    fresh = 0

    def join(first, second, a, b):
        nonlocal fresh
        fresh += 1
        joined = []
        for rows, count, lit in ((first, a, fresh), (second, b, -fresh)):
            short = sorted((i for i, row in enumerate(rows) if len(row) < 4),
                           key=lambda i: (len(rows[i]), i))
            assert len(short) >= count > 0
            marked = set(short[:count])
            joined.extend(row + (lit,) if i in marked else row for i, row in enumerate(rows))
        return tuple(joined)

    def emit(j):
        nonlocal fresh
        if not j:
            return ((),)
        if j == 6:
            shift = fresh
            fresh += 5
            return tuple(tuple((shift + abs(v))*(1 if v > 0 else -1) for v in row) for row in SEVEN)
        left, right, a, b = FOUR[j]
        return join(emit(left), emit(right), a, b)

    left = emit(15)
    for _ in range(extra_pairs):
        left = join(left, emit(15), 1, 1)
    result = join(left, emit(17), 2, 3)
    assert all(len(row) == 4 for row in result)
    return result


def physical_six():
    """Expand the actual occurrence masks of the 404-cell protected-split certificate."""
    fresh = 0

    def emit(j):
        nonlocal fresh
        if not j:
            return [()]
        steps = CERTIFICATE[j]
        groups = [emit(index) for index, _, _ in steps]
        protected = any(z for _, _, z in steps)
        sites = (fresh+1, fresh+2) if protected else (fresh+1,)
        fresh += len(sites)
        result = []
        for side, (rows, (_, mask, mark)) in enumerate(zip(groups, steps, strict=True)):
            short = sorted((i for i, row in enumerate(rows) if len(row) < 4),
                           key=lambda i: (len(rows[i]), any(len(t) == 2 for t in rows[i]), i))
            chosen = [i for k, i in enumerate(short) if mask >> k & 1]
            assert mask and mask < 1 << len(short)
            changed = {}
            for n, i in enumerate(chosen):
                if mark:
                    assert all(len(t) == 1 for t in rows[i])
                    term = tuple(-v for v in sites)
                else:
                    term = (sites[n % len(sites)] * (-1 if side and not protected else 1),)
                changed[i] = rows[i] + (term,)
            result.extend(changed.get(i, row) for i, row in enumerate(rows))
        return result

    result = []
    for row in emit(len(CERTIFICATE)-1):
        assert len(row) == 4
        singles = [t[0] for t in row if len(t) == 1]
        double = [t for t in row if len(t) == 2]
        if double:
            assert len(double) == 1
            result.append((*singles, *double[0]))
        else:
            fresh += 1
            result.append((*singles, fresh if singles[-1] > 0 else -fresh))
    return tuple(result)


def local_control():
    rows = [[(v,) for v in row] for row in SEVEN]
    assert satisfy_local(rows) is None
    assert all(satisfy_local(rows[:i] + rows[i+1:]) is not None for i in range(7))
    assert sorted(Counter(abs(v) for row in SEVEN for v in row).values()) == [2,5,5,5,5]
    open_lengths = [1,3,3,3]
    profiles = 0
    for marks in product((0,1), repeat=4):
        p = tuple(sorted(2*j-d for j, d in zip(open_lengths, marks, strict=True)))
        assert any(dominates(q, p) for q in BASIS) == any(marks)
        profiles += 1
    return profiles


def component_control(requests, expected, deficit, seed):
    rng = Random(seed)
    compiled = regularize_pair_requests(requests)
    sites = sorted({abs(v) for row in compiled.rows for v in row})
    names = dict(zip(sites, rng.sample(sites, len(sites)), strict=True))
    for v in sites:
        if rng.randrange(2):
            names[v] *= -1
    old = [tuple(names[abs(v)]*(1 if v > 0 else -1) for v in row) for row in compiled.rows]
    rng.shuffle(old)
    model = SplitProjectionSource(Counter(old))
    word, optimum, sizes = model.factored_optimum()
    roots, equations = model.aligned_system()
    degree = max(Counter(abs(v) for row in equations.values() for v in row).values())
    assert len(equations) - len({abs(v) for row in equations.values() for v in row}) == deficit
    assert model.cost(word) == optimum == expected
    assert max(Counter(abs(v) for row in requests for v in row).values()) == 4
    assert model.fit().loss >= optimum
    majority = Fraction(model.cost(majority_word(old)), len(old))
    print("active, coherent deficiency, merged maximum, physical optimum, older loss, majority, factors:",
          len(requests), deficit, degree, optimum, model.fit().loss, majority, dict(sizes), flush=True)
    return old


def native_control(old, expected):
    rng = Random(314359 + len(old))
    frames, checks, colors = triangle_inventory(old, 1633)
    raw = ordinary_rows(tuple(enumerate(frames)))
    switches = {v for v in sorted({abs(v) for row in raw for v in row}) if rng.randrange(2)}
    raw = [tuple(-v if abs(v) in switches else v for v in row) for row in raw]
    print("old rows, supported measurements, index alphabet, signed stars:",
          len(old), checks, colors, len(frames), flush=True)
    for decorated in (False, True):
        _, _, blocks = print_native(raw, decorated)
        printed = [row[::-1] for block in blocks for row in block]
        del blocks
        rng.shuffle(printed)
        result = split_triangle_words(printed)
        assert result and result.old_loss == expected and result.length == 1
        assert result.shared_cost == 2 * expected and result.costs == (expected, expected)
        assert tuple(literal_score(printed, word) for word in result.words) == result.costs
        print("received rows, inferred length, old loss, both word losses:",
              len(printed), result.length, result.old_loss, result.costs, flush=True)
        del result, printed


if __name__ == "__main__":
    print("marked local profiles:", local_control(), flush=True)
    four, _ = split_formula(FOUR, 4)
    component_control(split_occurrences(four, 0), 0, 1, 551)
    for q in (0, 1, 4):
        logical = seven_atom_template(q)
        assert len(logical) == 235 + 137*q
        old = component_control(split_occurrences(logical, 22), 0, 23+13*q, 552+q)
        if q == 0:
            degree_five_old = old
    six = physical_six()
    assert len(six) == 404
    degree_six_old = component_control(six, 1, 1, 581)
    native_control(degree_five_old, 0)
    native_control(degree_six_old, 1)
