"""All old coefficient choices, actual physical pairs and sparse unit controls."""
from hashlib import sha256
from itertools import product
from random import Random

from check_old_demand_zeros_without_any_internal_block_order import triangle
from check_scattered_common_zeros_across_a_pad_automorphism import D, M, K, N, P, instance
from extending_graph_readings_to_scattered_physical_words import Section, extend_pair, from_scattered
from joint_cover_on_reindexed_demand_checks import basis
from linear_support_by_two_recovered_evaluation_spaces import dot


def small(q):
    chart, words = triangle(q, False)
    H = basis(q, (row[:152] for _, row in chart.pivots), 152)
    zero = range(11, 19) if q == 3 else range(3, 11)
    blocks = tuple(tuple(range(8*i, 8*i+8)) for i in range(19))
    return Section(q, H, chart.project, blocks, 3, zero), H, words


def large(q, free):
    order = Random(280441).sample(range(N), N)
    H, words = instance(q, order, private_unit=free and q == 5)
    actual = [frozenset(i for i, x in enumerate(order) if x//M == j) for j in range(D)]
    pads = {j: tuple(sorted(actual[j])) for j in P[q][:11]}
    lift = from_scattered(q, H, D, M, 1, 4, K, pads, 6, P[q])
    misplaced = {c for j, ids in enumerate(lift.blocks) for c in ids if c not in actual[j]}
    assert misplaced <= lift.free
    assert bool(misplaced) == (free and q == 5)
    print(q, "private units", len(lift.free), "misplaced", len(misplaced))
    return lift, H, words


def zeros(v):
    return sum(1 << i for i, x in enumerate(v) if not x)


def all_words(section, H, words):
    out = []
    q = section.q
    g = section.g
    total = 0
    max_trials = 0
    digest = sha256()
    for supplied, truth in words:
        ans = section.extend(supplied)
        measured = section.project(supplied)
        restored = section.project(ans.word)
        assert restored[:g] == ans.graph_values == measured[:g]
        assert zeros(restored[:g]) == zeros(truth[:g])
        assert restored[section.scalar]
        if measured[section.scalar]:
            assert measured == restored
        assert all(dot(h, ans.word) % q == 0 for h in H)
        assert all(ans.word[j] == 1 for j in section.free)
        total += ans.trials
        max_trials = max(max_trials, ans.trials)
        digest.update(bytes(ans.word))
        out.append((supplied, ans.word, zeros(truth[:g]), zeros(truth),
                    zeros(supplied), zeros(ans.initial), zeros(ans.word)))
    print(q, "full words", len(words), "checks each", len(H), "trials", total,
          "maximum", max_trials, "sha256", digest.hexdigest())
    return out


def check(builder, small_test=False):
    left, H, x = builder(3)
    right, G, y = builder(5)
    A = all_words(left, H, x)
    B = all_words(right, G, y)
    valid = both = before = initial = after = projected = bare = 0
    first = False
    checked = set()
    for a, b in product(A, B):
        if a[2] & b[2]:
            if "bad" not in checked:
                assert extend_pair(left, right, a[0], b[0]) is None
                checked.add("bad")
            continue
        valid += 1
        before += not (a[4] & b[4])
        initial += not (a[5] & b[5])
        after += not (a[6] & b[6])
        assert not (a[6] & b[6])
        if not (a[3] & b[3]):
            projected += 1
            bare += not (a[4] & b[4])
            if not first and a[4] & b[4]:
                print("first raw miss", (a[4] & b[4]).bit_count())
                first = True
        no_scalars = ((a[3] >> left.scalar) & 1, (b[3] >> right.scalar) & 1)
        both += no_scalars == (1, 1)
        if no_scalars not in checked:
            assert extend_pair(left, right, a[0], b[0]) == (a[1], b[1])
            checked.add(no_scalars)
    print("graph", valid, "both scalars initially zero", both, "physical before",
          before, "initial section", initial, "after", after, "old", projected,
          "already physical among old", bare)
    assert after == valid and len(checked) == 5
    assert both == (182 if small_test else 2184)
    assert valid == both*15 and projected == both*8
    assert 0 <= initial < valid
    if small_test:
        assert bare == 1


if __name__ == "__main__":
    check(small, True)
    for free in (False, True):
        check(lambda q: large(q, free))
