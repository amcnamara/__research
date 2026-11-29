"""Test optimal local responses and the sign-independent matching-menu loss certificate."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product
from random import Random

from check_anonymous_parent_and_matched_words_on_consistency_rings import (
    check_schedule, guarded_parent, torus_groups,
)
from check_imperfect_native_words_from_recovered_qhorn_charts import physical
from check_signed_ring_loss_on_two_scope_sat_reductions import scopes
from encoding_five_occurrence_sat_in_two_and_three_clause_scopes import encode, literal_row
from independent_separating_parities_for_two_scope_sat import read_scopes
from optimal_projected_labels_under_prescribed_sat_ring_matchings import (
    demands, optimal_labels, schedule_from_values, signs_against_menu,
)
from projected_clause_labels_on_the_compact_sat_source import gain_coefficients, power_enclosure, tuple_price_enclosure
from reading_variable_consistency_rings_from_signed_sat_clauses import forced_head_word, minority_pin, read_ring


def retained_pins():
    n = 0
    for holes in ({1, 5, 7}, {1, 4, 5}):
        for order, flips in product(permutations(range(3)), range(8)):
            named = {sum((h >> v & 1) << k for k, v in enumerate(order)) ^ flips for h in holes}
            allowed = set(range(8)) - named
            for k in range(3):
                pin = minority_pin(named, k)
                assert pin == ((flips >> k & 1) ^ int(order[k] == 1))
                for w in range(8):
                    if w >> k & 1 != pin:
                        continue
                    d = min((w ^ h).bit_count() for h in allowed)
                    best = [h for h in allowed if (w ^ h).bit_count() == d]
                    assert all(h >> k & 1 == pin for h in best)
                    n += len(best)
    return n


def brute_cycles():
    rng = Random(15782)
    scopes = [(1, 2, 3), (4, 5, 6), (1, 2, 4), (3, 5, 6)]
    schedules = [set(p) for p in combinations(range(1, 7), 2) if all(len(set(p).intersection(s)) == 1 for s in scopes)]
    cases = models = 0
    for _ in range(45):
        holes = {s: set(rng.sample(range(8), 2 if i < 2 else 3)) for i, s in enumerate(scopes)}
        rows = Counter(literal_row(s, h) for s, exc in holes.items() for h in exc)
        _, _, ends = read_scopes(rows)
        for schedule in schedules:
            got, _ = optimal_labels(rows, schedule)
            options = [set(range(8))-holes[s] for s in scopes]
            for i in (2, 3):
                s = scopes[i]
                (v,) = schedule.intersection(s)
                pin = minority_pin(holes[s], s.index(v))
                options[i] = {h for h in options[i] if h >> s.index(v) & 1 == pin}
            best = 7
            for labels in product(*options):
                chosen = dict(zip(scopes, labels))
                d = sum(len({chosen[s] >> s.index(v) & 1 for s in neighbors}) > 1 for v, neighbors in ends.items())
                best = min(d, best)
                models += 1
            assert got == best
            cases += 1
    return cases, models


def thresholds():
    h, gain = gain_coefficients()
    epsilon = Fraction(3, 2000)
    eta = Fraction(1, 1 << 25)
    product_rho = power_enclosure(1-epsilon, 10000, 90)[1]
    joint_rho = power_enclosure(1-epsilon**2/8, 25000000, 90)[1]
    floors = [h-gain[0]*r-32*eta for r in (product_rho, joint_rho)]
    assert floors[0] > Fraction(93903, 1000000) and floors[1] > Fraction(93765, 1000000)
    ratio = Fraction(8, 9)**4*Fraction(3, 2)
    assert ratio == Fraction(2048, 2187) and ratio**256*2**12 < 1
    return float(product_rho), float(joint_rho), *map(float, floors)


def exact_small_tail():
    # Count all 6^k hidden head choices against biased subsets of pinned sites.
    seen = 0
    for touches in ((2,)*6, (3, 3, 2, 2, 1, 1), (3, 3, 3, 3, 0, 0)):
        distribution = Counter(sum(a < k for a, k in zip(choices, touches))
                               for choices in product(range(6), repeat=len(touches)))
        mgf = sum(Fraction(n, 6**len(touches))*Fraction(2, 3)**c for c, n in distribution.items())
        assert mgf <= Fraction(8, 9)**len(touches)
        seen += sum(distribution.values())
    return seen


def menu_control(side, size, with_physical=False):
    rng = Random(651983+side)
    groups, exterior = torus_groups(side)
    n = 3*len(groups)
    seed, _ = guarded_parent(groups, exterior, {s[0]: 1 for s in groups})
    template = encode(seed)
    schedules = []
    for j in range(size):
        values = {v: rng.randrange(2) for v in template.rings}
        schedules.append(schedule_from_values(template, values, 9172+j))
    menu = [demands(template, s) for s in schedules]
    assert min(map(len, menu)) >= 2*n//3
    heads, potential, before, after, changes = signs_against_menu(groups, exterior, menu)
    if potential < 1:
        assert 12*min(before) > n and 48*len(changes) < n and 16*min(after) > n
    old, planted = guarded_parent(groups, exterior, heads)
    system = encode(old)
    for row, original in zip(system.rows, template.rows, strict=True):
        # Signed corners can switch order within a high. The scope itself is fixed.
        assert tuple(map(abs, row)) == tuple(map(abs, original))
    rows = Counter(system.rows)
    parent = read_ring(rows)
    full, adapted = parent.extend(forced_head_word(parent.old), matched=True)
    check_schedule(system.rows, full, adapted)
    assert optimal_labels(rows, adapted)[0] == 0
    measured = []
    sample = None
    for j in range(min(3, size)):
        d, local = optimal_labels(rows, schedules[j])
        assert d >= after[j]
        lo, hi = tuple_price_enclosure((20*n-d, 0, d), 10000, 54)
        assert lo-32*Fraction(1, 1 << 25) > Fraction(3, 32)
        measured.append((after[j], d, float(lo), float(hi)))
        if with_physical and j == 0:
            rules = scopes(system.rows)
            labels = {tuple(v-1 for v in s): h for s, h in local.items()}
            incident = {}
            for s, h in labels.items():
                for k, v in enumerate(s):
                    incident.setdefault(v, set()).add(h >> k & 1)
            target = next(v for v, values in incident.items() if len(values) == 2)
            sample = physical(rules, [labels, labels], 16, 896, 3, target=target)
    assert not any(not any(planted[abs(v)] ^ (v < 0) for v in r) for r in old)
    return n, size, float(potential), min(before), len(changes), min(after), measured, sample


if __name__ == "__main__":
    print("Gauge-transported nearest corners and all feasible labels in parallel-edge controls",
          retained_pins(), brute_cycles())
    print("Exact head outcomes, two collision upper bounds and actual native loss floors",
          exact_small_tail(), thresholds())
    print("Constructed hidden signs, optimal restricted populations and literal native scores",
          menu_control(4, 5, True))
    print("Deterministic large-menu certificate on a grid minor", menu_control(24, 16))
