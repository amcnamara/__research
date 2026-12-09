"""Literal native replays for arbitrary signed star pairings at fixed bundle parities."""

from fractions import Fraction
from itertools import permutations, product
from math import comb
from random import Random

from check_amplified_named_sat_words_from_reversible_preparations import literal_loss
from check_sat_loss_at_five_row_junctions import print_native
from coupling_disjoint_sat_stars_at_fixed_bundle_parities import MatchedFiberRepair, ONE_FREE, TWO_FREE, star_mean
from high_girth_tables_for_balanced_pivot_sources import ordinary_rows
from native_words_at_the_last_sat_temperature_after_a_private_message import LastCellNativeWords
from repairing_scrambled_signed_sat_banks_at_fixed_bundle_parities import ScrambledBankRepair


def small_laws():
    maps = 0
    for perm, signs, a, b in product(permutations(range(4)), range(16), range(2), range(2)):
        edit = (signs.bit_count() ^ a ^ b) & 1
        image = set()
        for x in range(16):
            if x.bit_count() % 2 != a:
                continue
            y = sum((1 ^ ((x ^ signs) >> i & 1) ^ (edit and i == 3)) << perm[i]
                    for i in range(4))
            assert y.bit_count() % 2 == b
            assert all(((x >> i) ^ (y >> perm[i]) ^ (signs >> i)) & 1 for i in (0, 1))
            image.add(y)
        assert len(image) == 8
        maps += 1
    rng = Random(109938)
    ways = 0
    for mask in range(256):
        perm = rng.sample(range(4), 4)
        rows = tuple((1 << j, rng.randrange(2), 16 << perm[j], rng.randrange(2)) for j in range(4))
        for p, q in product(range(2), repeat=2):
            hidden = [z for z in range(256) if (z & 15).bit_count() % 2 == p and (z >> 4).bit_count() % 2 == q]
            fixed = rng.choice(hidden) & mask
            costs = []
            for z in hidden:
                if z & mask == fixed:
                    failed = [bool(z & i) == a and bool(z & j) == b for i, a, j, b in rows]
                    costs.append(min(sum(failed[:2]), sum(failed[2:])))
            assert star_mean(rows, (15, 240), (p, q), mask, fixed) == Fraction(sum(costs), len(costs))
            ways += 1
    assert TWO_FREE == Fraction(405989817103029675 + 3 * 5014575, 2 ** 57)
    assert ONE_FREE == Fraction(216556215, 33554432)
    threshold = Fraction(45, 16)
    assert TWO_FREE * 608 / 609 < threshold < TWO_FREE * 609 / 610
    print("all reduced signed bijections, conditional laws, two-free and one-free upper prices",
          maps, ways, TWO_FREE, ONE_FREE, flush=True)


def dense_obstruction():
    s = Fraction(1021, 1024)
    weights = [comb(15, i) * 3 ** (15-i) for i in range(16)]
    z = sum(a * b * s ** min(i, j) for i, a in enumerate(weights)
            for j, b in enumerate(weights)) / 4 ** 30
    assert z ** 16 / s ** 45 < 1 - Fraction(1, 10003)
    # 30 log(2) < 21 and (7,000,000/2)/(16*10,003) > 21.
    assert 7_000_000 > 2 * 16 * 10003 * 21
    print("dense random-sign first moment, exact rational certificate at", s, flush=True)


def generated_stars(size, clean_word=None, parallel=False, pinned_word=None):
    if size < 6 or size % 2:
        raise ValueError("the free circular ladder needs an even number of at least six groups")
    edges = [(i + 3, (i + 1) % size + 3) for i in range(size)]
    edges += [(i + 3, i + size // 2 + 3) for i in range(size // 2)]
    if parallel:
        edges += edges.copy()
    free_count = len(edges)
    edges += [(1, 3), (0, 1), (1, 2), (0, 2)]
    stars = []
    changed = []
    for k, (u, v) in enumerate(edges):
        dirty = clean_word is not None and k < free_count and k % 3 == 0
        left = list(range(30))
        right = [15 * (j // 15) + (j % 15 + 3 * k + 1) % 15 for j in range(30)]
        if dirty:
            # Two intersecting bank splits remain visibly different from the clean split.
            t = k % 15
            left[t], left[15 + t] = left[15 + t], left[t]
            right[t], right[15 + t] = right[15 + t], right[t]
            changed.append(k)
        slots = []
        for j, (x, y) in enumerate(zip(left, right, strict=True)):
            i, h = 30 * u + x + 1, 30 * v + y + 1
            s = (j + 7 * k) % 15 < 7
            t = s ^ ((k + j // 15) % 3 == 1)
            if dirty:
                s, t = clean_word[i], clean_word[h]
            if k >= free_count and pinned_word is not None:
                s = pinned_word[i] if u < 3 else 0
                t = pinned_word[h] if v < 3 else 0
            slots.extend(((-1 if s else 1) * i, (-1 if t else 1) * h))
        stars.append((k, tuple(slots)))
    return stars, tuple(changed)


def printed(stars, decorated):
    clauses = [c for block in print_native(ordinary_rows(stars), decorated)[2] for c in block]
    Random(971824).shuffle(clauses)
    return LastCellNativeWords(clauses)


def cost(native, word):
    return literal_loss(native.printed, word, {abs(v) for row in native.printed for v in row})


def physical(size, decorated):
    raw_bits = Random(28845).getrandbits(30 * (size + 3))
    exterior = {v: (raw_bits >> (v-1)) & 1 for v in range(1, 30 * (size + 3) + 1)}
    stars, _ = generated_stars(size, pinned_word=exterior)
    clean = printed(stars, decorated)
    addresses = tuple(range(len(stars)))
    incumbent = ScrambledBankRepair(clean, addresses, 1)
    initial = incumbent.named.canonical(exterior)
    _, fixed_input = clean.complete(initial)
    old = incumbent.repair(fixed_input)
    assert cost(clean, old.physical) == old.loss
    altered, changed = generated_stars(size, old.physical, pinned_word=exterior)
    raw = printed(altered, decorated)
    solver = MatchedFiberRepair(raw, addresses, 1)
    start = solver.named.canonical(fixed_input)
    assert start == initial
    unchanged = cost(raw, old.physical)
    rebuilt_cost, rebuilt = raw.complete(solver.named.canonical(old.physical))
    assert cost(raw, rebuilt) == rebuilt_cost >= 15 * len(changed)
    for omit in [()] + [(k,) for k in addresses]:
        try:
            ScrambledBankRepair(raw, addresses, 1, calibrate_except=omit)
        except ValueError as e:
            assert "partitions" in str(e)
        else:
            raise AssertionError("an omitted pivot restored the broken bank charts")
    try:
        result = solver.named.repair(fixed_input)
    except ValueError as exc:
        previous = str(exc)
    else:
        previous = cost(raw, result.physical)
    answer = solver.repair(fixed_input)
    assert answer.loss == cost(raw, answer.physical)
    assert answer.contacts == (3 * size // 2, 1, 3) and len(answer.matched) == size // 2
    assert answer.bound < Fraction(45 * len(stars), 16) < min(unchanged, rebuilt_cost)
    delta = start ^ answer.canonical
    assert delta & solver.named.fiber.pinned == 0
    assert all((delta & row).bit_count() % 2 == 0 for row in raw.rows)
    assert all((delta & group).bit_count() % 2 == 0 for group in solver.groups.values())
    solver.matched = ()
    independent = solver.repair(fixed_input)
    assert independent.loss == cost(raw, independent.physical)
    assert independent.mean > Fraction(45 * len(stars), 16)
    print("original format, free groups, pivots, printed clauses, changed stars, fixed frame, best same exterior, "
          "old conserved solver, matching size, exact mean, worst bound, coupled literal score, "
          "empty-matching initial mean and verified cost",
          decorated, size, len(stars), len(raw.printed), len(changed), unchanged,
          rebuilt_cost, previous, len(answer.matched), answer.mean, float(answer.bound), answer.loss,
          independent.mean, independent.loss, flush=True)
    return answer.loss, answer.mean, rebuilt_cost


def parallel_control(decorated):
    stars, _ = generated_stars(6, parallel=True)
    roster = tuple(site for j in range(30) for site in (3 * 30 + j + 1, 4 * 30 + j + 1))
    stars[0] = (0, roster)
    stars[9] = (9, tuple(-v if k % 2 else v for k, v in enumerate(roster)))
    raw = printed(stars, decorated)
    solver = MatchedFiberRepair(raw, range(len(stars)), 1)
    assert not solver.matched
    _, start = raw.complete(0)
    answer = solver.repair(start)
    assert cost(raw, answer.physical) == answer.loss <= answer.mean
    assert answer.bound > Fraction(45 * len(stars), 16)
    # For the natural same-index coupling from copy zero, copy nine has two
    # banks of equal literals. Both ends below have even parity.
    exterior = {abs(raw.mapping[v]): False for v in raw.sites}
    for j in range(30):
        exterior[3 * 30 + j + 1] = j % 15 >= 7
        exterior[4 * 30 + j + 1] = not exterior[3 * 30 + j + 1]
    total, full = raw.complete(solver.named.canonical(exterior))
    assert cost(raw, full) == total
    old_rows = ordinary_rows(stars)
    bad = [sum(not any(full[abs(v)] != (v < 0) for v in row) for row in old_rows[k*30:(k+1)*30])
           for k in (0, 9)]
    assert bad == [0, 7]
    expected_copy = sum(min(i,j) * comb(15,i) * comb(15,j) for i in range(16)
                        for j in range(16) if (i + j) % 2 == 0) / Fraction(2 ** 29)
    assert expected_copy == ONE_FREE > 2 * TWO_FREE
    print("parallel copies, format, matched, real mean, scored output, two copy costs and second copy mean",
          decorated, len(answer.matched), answer.mean, answer.loss, bad, expected_copy, flush=True)


if __name__ == "__main__":
    small_laws()
    dense_obstruction()
    assert physical(32, False) == physical(32, True)
    for fmt in (False, True):
        parallel_control(fmt)
