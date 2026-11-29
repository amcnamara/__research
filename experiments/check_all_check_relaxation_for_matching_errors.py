"""Exact controls for parity-polytope decoding with an unknown matching of errors."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import comb
from random import Random

from affine_product_side_search import bit_rank
from check_parity_scores_at_five_row_junctions import realize_source_word
from check_sat_loss_at_five_row_junctions import literal_masks, loss
from near_parity_signs_for_blind_row_bases import cyclic_latin_scopes
from odd_bases_on_signed_source_clauses import odd_equation
from overlapping_matching_error_patches import PatchParity, dependencies, indices
from parity_check_relaxation_for_matching_errors import (
    accepts_check, accepts_check_pair, decode_marked_leaves, disjoint_basis_groups, draw_within_group,
    matching_colors, span_words,
)


def pair_hulls():
    """Compare with literal convex combinations of the four feasible words on four flags."""
    comparisons = 0
    for first, second in combinations(range(1, 16), 2):
        for right in range(4):
            words = [x for x in range(16)
                     if (x & first).bit_count() % 2 + 2 * ((x & second).bit_count() % 2) == right]
            assert len(words) == 4
            mixtures = set()
            for a in range(5):
                for b in range(5 - a):
                    for c in range(5 - a - b):
                        masses = (a, b, c, 4 - a - b - c)
                        marginals = tuple(sum(p * ((x >> j) & 1) for x, p in zip(words, masses))
                                          for j in range(4))
                        mixtures.add(marginals)
            for weights in product(range(0, 5, 2), repeat=4):
                joint = accepts_check_pair(first, second, right, weights, 4)
                singles = all(accepts_check(row, parity, weights, 4) for row, parity in
                              ((first, right & 1), (second, right >> 1),
                               (first ^ second, right.bit_count() % 2)))
                assert joint == singles == (weights in mixtures)
                comparisons += 1
    return comparisons


def bank_fibers():
    rng = Random(18966)
    totals = Counter()
    for rank, count, extras in product(range(1, 5), (1, 2, 3), range(3)):
        for _ in range(4):
            columns = [1 << j for j in range(rank) for _ in range(2 * count)]
            # Delete known flags before using the remaining physical columns.
            columns.extend(rng.randrange(1 << rank) for _ in range(extras + 2))
            pinned = (1 << (len(columns) - 1)) | (1 << (len(columns) - 2))
            free = ((1 << len(columns)) - 1) ^ pinned
            order = rng.sample(range(free.bit_count()), free.bit_count())
            columns[:len(order)] = [columns[j] for j in order]
            rows = [sum(((col >> i) & 1) << j for j, col in enumerate(columns))
                    for i in range(rank)]
            groups = disjoint_basis_groups(rows, free, count)
            assert sum(groups) == free and sum(h.bit_count() for h in groups) == free.bit_count()
            local_words = []
            for group in groups:
                for j in indices(group):
                    assert len(bit_rank(row & (group ^ (1 << j)) for row in rows)) == rank
                words = span_words([1 << j for j in indices(group)])
                local_words.append([(x, sum(((x & row).bit_count() % 2) << i
                                             for i, row in enumerate(rows))) for x in words])
            for right in range(1 << rank):
                per_site = Counter()
                for group, words in zip(groups, local_words):
                    fiber = [x for x, syndrome in words if syndrome == right]
                    sample = draw_within_group(rows, right, group, rng)
                    assert sample in fiber
                    for j in indices(group):
                        per_site[j] += Fraction(sum((x >> j) & 1 for x in fiber),
                                                count * len(fiber))
                    totals["fiber words"] += len(fiber)
                assert set(per_site.values()) == {Fraction(1, 2 * count)}
                assert set(per_site) == set(indices(free))
                totals["affine mixtures"] += 1
    return dict(totals)


def latin_certificate():
    rows = cyclic_latin_scopes(5)
    diagonal = sum(1 << (6 * i) for i in range(5))
    instance = PatchParity(rows, [int(j % 6 == 0) for j in range(25)])
    assert instance.rank == 13
    dual = span_words(dependencies(instance.rows))
    assert len(dual) == 4096 and min(h.bit_count() for h in dual[1:]) == 6
    optimal = [1 - ((diagonal >> j) & 1) for j in range(25)]
    covering = []
    for h in dual[1:]:
        parity = (h & diagonal).bit_count() % 2
        assert accepts_check(h, parity, optimal, 5)
        assert accepts_check(h, parity, [1] * 25, 6)
        if parity and h.bit_count() == 6:
            covering.append(h)
    assert len(covering) == 20
    assert [sum((h >> i) & 1 for h in covering) for i in range(25)] == [
        4 if diagonal >> i & 1 else 5 for i in range(25)]

    by_cost = Counter()
    best_masks = Counter()
    actual = Counter()
    all_masks = set()
    backbone = Counter()
    for word in range(1 << 15):
        errors = diagonal ^ sum(((word & row).bit_count() % 2) << i
                                for i, row in enumerate(instance.rows))
        off = errors & ~diagonal
        if all(not (instance.near[i] & off) for i in indices(off)):
            backbone[off] += 1
        by_cost[errors.bit_count()] += 1
        all_masks.add(errors)
        if errors.bit_count() == 4:
            best_masks[errors] += 1
        if all(not (instance.near[i] & errors) for i in indices(errors)):
            actual[errors] += 1
    assert backbone == {0: 4}
    assert min(by_cost) == 4 and by_cost[4] == 40
    assert actual == {diagonal: 4} and len(best_masks) == 10
    assert all(not errors & diagonal and count == 4 for errors, count in best_masks.items())
    for i in range(25):
        assert sum((errors >> i) & 1 for errors in best_masks) == 2 * optimal[i]
    for errors in best_masks:
        conflicts = sum((instance.near[i] & errors).bit_count() for i in indices(errors)) // 2
        assert conflicts == 2
    shifts = [sum(1 << (5 * i + (i + delta) % 5) for i in range(5)) for delta in range(1, 5)]
    assert all(all(not (instance.near[i] & group) for i in indices(group)) for group in shifts)
    assert sum(shifts) == ((1 << 25) - 1) ^ diagonal
    assert not set(best_masks) & set(shifts)
    return {"dual checks": len(dual) - 1, "raw words": 1 << 15,
            "coset atoms": len(all_masks), "minimizing masks": len(best_masks),
            "cover inequalities": len(covering), "integer objective": diagonal.bit_count(),
            "fractional objective": sum(optimal) // 5}


def marked_grid(side, rng):
    labels, rows, marked, leaf_names = {}, [], set(), []
    directions = ((1, 0), (0, 1), (-1, 0), (0, -1))

    def name(cell, leaf, color, index):
        key = (cell, leaf, color, index)
        if color < 2:
            if (leaf and index == 0) or (not leaf and index == 4):
                key = ("attachment", cell, color)
            elif not leaf:
                dx, dy = directions[index]
                neighbor = cell[0] + dx, cell[1] + dy
                if all(0 <= v < side for v in neighbor):
                    key = ("link", tuple(sorted((cell, neighbor))), color)
        return labels.setdefault(key, len(labels) + 1)

    for cell in product(range(side), repeat=2):
        for leaf in (False, True):
            ids = [name(cell, leaf, color, i) for color in range(3) for i in range(5)]
            if leaf:
                leaf_names.append(ids)
            for i, j in product(range(5), repeat=2):
                if i == j and not leaf:
                    continue
                scope = (ids[i], ids[5 + j], ids[10 + (i + j) % 5])
                if leaf and i == j:
                    corner = (3, 5, 6)[len(marked) % 3]
                    marked.add(len(rows))
                else:
                    corner = rng.choice((1, 2, 4, 7))
                rows.append(tuple(-v if corner >> pos & 1 else v for pos, v in enumerate(scope)))
    switch = rng.getrandbits(len(labels))
    names = rng.sample(range(1, len(labels) + 1), len(labels))

    def switched(v):
        return names[abs(v) - 1] * (-1 if (v < 0) ^ bool(switch >> (abs(v) - 1) & 1) else 1)

    order = rng.sample(range(len(rows)), len(rows))
    signed = tuple(tuple(switched(v) for v in rng.sample(rows[j], 3)) for j in order)
    mark_mask = sum(1 << i for i, j in enumerate(order) if j in marked)
    plant = sum(1 << (names[i] - 1) for i in indices(switch))
    leaf_names = [[names[v - 1] for v in ids] for ids in leaf_names]
    return signed, mark_mask, plant, order, leaf_names


def planted_grid_words(leaf_names, plant, touched, rng, eight=()):
    """Glue actual four-error row syndromes to the physical zero (switched) backbone."""
    word = plant
    expected = set()
    for cell, names in enumerate(leaf_names):
        if cell in touched:
            expected.update(45 * cell + 20 + 6 * i for i in range(5))
            continue
        # Apply the affine symmetry to a genuine local word with four or eight errors.
        scale, shift = rng.randrange(1, 5), rng.randrange(5)
        local = 0
        initial = 124 if cell in eight else 1426
        for i in indices(initial):
            color, index = divmod(i, 5)
            mapped = (scale * index + (2 if color == 2 else 1) * shift) % 5
            local |= 1 << (5 * color + mapped)
        a, b = local & 1, (local >> 5) & 1
        for color, flip in enumerate((a, b, a ^ b)):
            if flip:
                local ^= 31 << (5 * color)
        assert local & 33 == 0
        for j in indices(local):
            word ^= 1 << (names[j] - 1)
        pairs = ((0, 1), (1, 0), (2, 3), (2, 4), (3, 2), (3, 4), (4, 2), (4, 3)) if (
            cell in eight) else ((0, 2), (0, 3), (1, 0), (4, 0))
        for i, j in pairs:
            x, y = (scale * i + shift) % 5, (scale * j + shift) % 5
            expected.add(45 * cell + 20 + 5 * x + y)
    return word, expected


def grid_checks():
    rng = Random(8493790)
    totals = []
    for side in (1, 2, 3, 4):
        signed, true_mask, plant, order, leaf_names = marked_grid(side, rng)
        rhs = tuple(odd_equation(row)[1] for row in signed)
        rhs_mask = sum(b << i for i, b in enumerate(rhs))
        native_masks = literal_masks(signed)
        instance = PatchParity(signed, rhs)
        assert instance.rank == len(instance.names) - 2
        pairs = [tuple(sorted(pair)) for row in instance.scopes for pair in combinations(row, 2)]
        assert len(pairs) == len(set(pairs))
        assert max(x.bit_count() for x in instance.stars.values()) == 9
        dual_basis = dependencies(instance.rows)
        cells = side**2
        checks = 0
        for _ in range(40):
            fixed = rng.sample(range(len(signed)), rng.randrange(cells + 1))
            touched = {order[j] // 45 for j in fixed if order[j] % 45 >= 20}
            weights = []
            delta = [rng.randrange(5) for _ in range(cells)]
            selection = 0
            for j, old in enumerate(order):
                cell, local = divmod(old, 45)
                leaf = local >= 20
                x, y = divmod(local - 20, 5)
                diagonal = leaf and x == y
                weights.append((5 * diagonal if cell in touched else int(leaf and not diagonal)))
                choose = diagonal if cell in touched else (leaf and delta[cell] and
                                                           (y - x) % 5 == delta[cell])
                if choose:
                    selection |= 1 << j
            assert all(weights[j] == 5 * ((true_mask >> j) & 1) for j in fixed)
            assert all(not (instance.near[i] & selection) for i in indices(selection))
            assert all((selection >> j) & 1 == (true_mask >> j) & 1 for j in fixed)
            assert sum(weights) == 5 * (4 * cells + len(touched))
            word, expected = planted_grid_words(leaf_names, plant, touched, rng)
            errors = {order[i] for i, row in enumerate(signed) if
                      ((odd_equation(row)[0] & word).bit_count() % 2) ^ rhs[i]}
            assert errors == expected
            native_loss = loss(native_masks, word)
            assert native_loss <= len(errors)
            if not touched:
                assert len(errors) == 4 * cells
                assert 32 * native_loss < 3 * len(signed)
            for _ in range(18):
                h = 0
                for v in dual_basis:
                    if rng.randrange(2):
                        h ^= v
                assert accepts_check(h, (rhs_mask & h).bit_count() % 2, weights, 5)
                checks += 1
        if cells % 4 == 0:
            for _ in range(40):
                eight = set(rng.sample(range(cells), cells // 4))
                word, expected = planted_grid_words(leaf_names, plant, set(), rng, eight)
                errors = {order[i] for i, row in enumerate(signed)
                          if ((odd_equation(row)[0] & word).bit_count() % 2) ^ rhs[i]}
                assert errors == expected and len(errors) == true_mask.bit_count()
                assert all((x % 45 - 20) % 6 != 0 for x in errors)
        words, found_errors, groups = decode_marked_leaves(signed)
        assert found_errors == true_mask and len(words) == 4 and plant in words
        scores = sorted(loss(native_masks, word) for word in words)
        k = true_mask.bit_count()
        assert scores == [0, k // 3, (k + 1) // 3, (k + 2) // 3]
        assert all(32 * cost < 3 * len(signed) for cost in scores)
        native = sum(realize_source_word(signed, word, flag) for word in words
                     for flag in (False, True))
        totals.append((side, len(signed), groups, scores, native, checks))
    return totals


def branching_prefixes():
    # Rows are vertices of this connected cubic graph; every site is an edge with two ends.
    # Its only nonzero row dependency is all 30 rows. The value of a true error is irrelevant
    # to the fractional feasibility control, so we exercise both children of each free choice.
    duads = tuple(combinations(range(6), 2))
    triples = [t for t in combinations(duads, 3) if len(set().union(*t)) == 6]
    scopes, site = [[] for _ in range(30)], 0
    for j, triple in enumerate(triples, len(duads)):
        for duad in triple:
            site += 1
            scopes[j].append(site)
            scopes[duads.index(duad)].append(site)
    instance = PatchParity(scopes, [0] * 30)
    full = (1 << 30) - 1
    assert dependencies(instance.rows) == (full,)
    nodes = leaves = 0
    for variant in range(6):
        def check(free, ones, depth):
            nonlocal nodes, leaves
            unit = 30 - 4 * depth
            weights = [unit if ones >> j & 1 else (free >> j) & 1 for j in range(30)]
            assert all(accepts_check(full, right, weights, unit) for right in (0, 1))
            colors = matching_colors(instance.near, free)
            assert len(colors) <= unit and sum(colors) == free
            for color in colors:
                atom = ones | color
                assert all(not (instance.near[i] & atom) for i in indices(atom))
            nodes += 1
            if depth == 5:
                leaves += 1
                return
            choose = max(indices(free), key=lambda i: ((instance.near[i] & free).bit_count(),
                                                       (i + 5 * variant) % 30))
            bit = 1 << choose
            check(free ^ bit, ones, depth + 1)
            check(free & ~(instance.near[choose] | bit), ones | bit, depth + 1)
        check(full, 0, 0)
    assert leaves == 6 * 2**5
    return nodes, leaves


def check_hash_certificate():
    rng = Random(7431)
    # Two independent repetition words on eight flags; the true mask is a nearest word.
    columns = (1, 1, 1, 1, 2, 2, 2, 2)
    rows = [sum(((col >> k) & 1) << j for j, col in enumerate(columns)) for k in range(2)]
    # The error coset is the image of the two rows, translated by one bit from each group.
    planted = 17
    feasible = [x ^ planted for x in span_words(rows)]
    assert min(x.bit_count() for x in feasible) == 2
    dual = [h for h in range(256) if all((h & row).bit_count() % 2 == 0 for row in rows)]
    cheaper = [w for w in range(256) if w.bit_count() < 2]
    false_hits = 0
    for word in cheaper:
        for rank_budget in (1, 2, 3):
            one = sum((h & (word ^ planted)).bit_count() % 2 == 0 for h in dual)
            assert 2 * one == len(dual)
            assert Fraction(one, len(dual))**rank_budget == Fraction(1, 2**rank_budget)
            false_hits += 1
    trials = passed = 0
    for _ in range(160):
        sketch = rng.choices(dual, k=6)
        low = [x for x in cheaper if all((h & (x ^ planted)).bit_count() % 2 == 0 for h in sketch)]
        trials += 1
        passed += not low
    assert 2 * passed > trials and len(cheaper) == sum(comb(8, j) for j in range(2))
    return false_hits, passed, trials


if __name__ == "__main__":
    print("Exact paired-check hulls", pair_hulls(), flush=True)
    print("Uniform pinned affine mixtures", bank_fibers(), flush=True)
    print("Full Latin coset and matching certificates", latin_certificate(), flush=True)
    print("Row-branch prefixes and surviving leaves", branching_prefixes(), flush=True)
    print("Unmarked grid recognition, original losses, both printers and pinned checks", grid_checks(),
          flush=True)
    print("Random check selection control", check_hash_certificate(), flush=True)
