"""Independently count two-copy projections and test the orientation step in both native printers."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from math import comb, factorial

import numpy as np

from check_blind_frame_transport_on_the_two_link_sat_prints import LiteralFile
from check_sat_loss_at_five_row_junctions import print_native
from check_when_one_old_sat_majority_needs_several_right_evaluations import connected_modules
from projected_clause_labels_on_the_compact_sat_source import gain_coefficients
from replaying_cut_orientations_on_the_numbered_folded_quotient import complete_literal_word


def old_data(rows):
    votes = Counter(lit for row in rows for lit in row)
    names = {abs(lit) for lit in votes}
    assert all(votes[v] + votes[-v] == 5 for v in names)
    center = {v: int(votes[v] > votes[-v]) for v in names}
    good = [int(any(center[abs(lit)] == (lit > 0) for lit in row)) for row in rows]
    satisfied_at = Counter(abs(lit) for row, sat in zip(rows, good) if sat for lit in row)
    w = F(sum(min(satisfied_at[abs(lit)] for lit in row) for row, sat in zip(rows, good) if not sat),
          15*len(rows))
    return good, satisfied_at, w


def two_copy_check(rows, policy):
    good, satisfied_at, w = old_data(rows)
    scopes = [tuple(map(abs, row)) for row in rows]
    bins = defaultdict(Counter)
    denominator = 15**2
    conditional_safe = 0
    for i, a in enumerate(scopes):
        for j, b in enumerate(scopes):
            if policy == "separate":
                ka, kb = i % 3, j % 3
            elif policy == "coupled":
                ka, kb = j % 3, i % 3
            elif policy == "mixed":
                ka, kb = (j//4+i) % 3, (j+2*i) % 3
            else:
                raise ValueError("unknown nearest tie policy")
            fail_a, fail_b = 1-good[i], 1-good[j]
            conditional_safe += ((15-fail_a*satisfied_at[a[ka]]) *
                                 (15-fail_b*satisfied_at[b[kb]]))
            for ia, x in enumerate(a):
                for ib, y in enumerate(b):
                    change = (fail_a*(ia == ka)) + 2*(fail_b*(ib == kb))
                    bins[x, y][change, good[i]+2*good[j]] += 1
    pairs = collision = safe = left = right = 0
    for records in bins.values():
        assert sum(records.values()) == 25
        for (a, _), na in records.items():
            for (b, second_satisfied), nb in records.items():
                mass = na*nb
                pairs += mass
                collision += mass*(a == b)
                left += mass*((a ^ b) & 1 == 0)
                right += mass*((a ^ b) & 2 == 0)
                safe += mass*(a & second_satisfied == 0)
                if a & second_satisfied:
                    assert a != b
    assert pairs == len(bins)*625
    rho = F(collision, pairs)
    assert rho <= F(safe, pairs) == F(conditional_safe, denominator*len(rows)**2) <= (1-w)**2
    product_of_marginals = F(left*right, pairs**2)
    if policy == "separate":
        assert rho == product_of_marginals
    v = F(len(rows)-sum(good), len(rows))
    assert w == 4*v/15
    return pairs, rho, product_of_marginals


def designated_control(rows):
    # After seeing its left query a failed clause can always repair a different coordinate.
    good, _, w = old_data(rows)
    checks = 0
    for row, sat in zip(rows, good):
        for j in range(3):
            repair = None if sat else (j+1) % 3
            assert repair != j
            counts = [int(k == repair) for k in range(3)]
            assert sum(counts) == 1-sat
            checks += 1
    assert w > 0
    return checks


def cost_bounds():
    h, gains = gain_coefficients()
    bernstein = [sum(gains[j]*F(comb(i, j), comb(14, j)) for j in range(i+1)) for i in range(15)]
    assert all(a > b for a, b in zip(bernstein, bernstein[1:]))
    d = max(bernstein)
    assert (h, d) == (F(27065987806868645, 2**58), F(44814046060476615, 2**58))
    eps, delta = F(1, 2**40), F(1, 2**25)
    tv = 3*eps + 5*eps/(1-eps)
    assert sum(F(7**j, factorial(j)) for j in range(20)) > 1090
    endpoint_error = F(26, 10**7 * 3**4)
    nearest = (1-eps)*(30*h-30*d/1090-F(15, 2)*delta-30*endpoint_error-915*tv)
    odd = 30*F(101, 100)*(F(5, 64)+F(26, 10**7))
    assert nearest > F(281283, 100000) > F(45, 16) > odd
    for u in (2757, 10500, 28_000_000_001, 10**15):
        v = F(11025, 105*4*u)
        assert 11025 <= 4*u and u*v == F(105, 4) and u*4*v/15 == 7
    return nearest, odd


def orientation_control():
    counts = Counter()
    for doubled in (False, True):
        exterior = {}
        first = []
        for j in range(30):
            a, b = 2*j+1, 2*j+2
            exterior[a], exterior[b] = 0, int(j % 15 >= 4)
            first.append((61 if j < 15 else -61, a, b))
        stars = {61: first}
        if doubled:
            stars[62] = [(62 if p > 0 else -62, -a, -b) for p, a, b in first]
        raw = [row for star in stars.values() for row in star]
        for decorated in (False, True):
            _, _, blocks = print_native(raw, decorated)
            rows = tuple(row for block in blocks for row in block)
            literal = LiteralFile(np.asarray(rows, dtype="<i4").tobytes())
            identity = {abs(v): abs(v) for row in rows for v in row}
            scores = []
            for orientation in (0, 1):
                bits = {v: b ^ orientation for v, b in exterior.items()}
                word, cost = complete_literal_word(rows, raw, decorated, identity, stars, bits)
                assert literal.score(word)[0] == cost
                scores.append(cost)
                counts["complete orientation controls"] += 1
                counts["literal orientation rows"] += len(rows)
            assert scores == ([4, 4] if doubled else [4, 0])
            assert F(sum(scores), 2) < F(45, 16)*len(stars)
    return counts


if __name__ == "__main__":
    counts = orientation_control()
    dependent = 0
    for modules, missed in ((1, 1), (2, 2)):
        rows = connected_modules(modules, missed)
        counts["left-aware repairs checked"] += designated_control(rows)
        for policy in ("separate", "coupled", "mixed"):
            pairs, rho, factorized = two_copy_check(rows, policy)
            dependent += rho != factorized
            counts["ordered two-copy comparisons"] += pairs
            print(modules, policy, rho, factorized)
    assert dependent > 0
    nearest, odd = cost_bounds()
    print(dict(counts), "correlated policies", dependent, "bounds", float(nearest), float(odd))
