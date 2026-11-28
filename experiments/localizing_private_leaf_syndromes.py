"""Exact Fourier and localization checks under the uniform perfect-word law."""

from collections import Counter
from fractions import Fraction as Q
from random import Random


def parity(mask):
    return mask.bit_count() % 2


def span(vectors):
    values = {0}
    for v in vectors:
        if v not in values:
            values |= {v ^ w for w in values}
    return values


def edge_masks(word, edges):
    cut = forced = 0
    for j, (v, w) in enumerate(edges):
        if (word >> v ^ word >> w) & 1:
            cut |= 1 << j
        elif not (word >> v & 1):
            forced |= 1 << j
    return cut, forced


def leaf_words(cut, forced):
    subset = cut
    while True:
        yield forced ^ subset
        if not subset:
            break
        subset = (subset - 1) & cut


def syndrome(probes, word, leaves):
    return sum(parity((a & word) ^ (b & leaves)) << j for j, (a, b) in enumerate(probes))


def lone_panel(edges, probes, threshold):
    k = len(probes)
    chars = []
    low_basis, low = [], {0}
    kept = 0
    for y in range(1 << k):
        a = b = 0
        for j, (ax, bz) in enumerate(probes):
            if y >> j & 1:
                a ^= ax
                b ^= bz
        diff = [(1 << v) ^ (1 << w) for j, (v, w) in enumerate(edges) if b >> j & 1]
        # Independent implementation of incidence rank, using all row sums at these small sizes.
        rank = len(span(diff)).bit_length() - 1
        chars.append((a, b, rank))
        if rank <= threshold and y not in low:
            low_basis.append(y)
            low |= {z ^ y for z in low}
            kept |= b
    endpoints = {v for j, edge in enumerate(edges) if kept >> j & 1 for v in edge}
    assert len(endpoints) <= 2 * len(low_basis) * threshold
    assert all(chars[y][1] & ~kept == 0 for y in low)
    return chars, low, kept


def histogram(probes, word, cut, forced):
    return Counter(syndrome(probes, word, z) for z in leaf_words(cut, forced))


def total_variation(p, q):
    return sum(abs(x - y) for x, y in zip(p, q)) / 2


def check_panel(n, edges, probes, threshold):
    k = len(probes)
    size = 1 << k
    chars, low, kept = lone_panel(edges, probes, threshold)
    perpendicular = [s for s in range(size) if all(not parity(s & y) for y in low)]
    weight = rare_weight = 0
    tv_sum = Q(0)
    uncut_counts = [0] * size
    good = bad = 0
    for x in range(1 << n):
        cut, forced = edge_masks(x, edges)
        mass = 1 << cut.bit_count()
        weight += mass
        counts = histogram(probes, x, cut, forced)
        local = histogram(probes, x, cut & kept, forced & kept)
        local_mass = 1 << (cut & kept).bit_count()
        true = [Q(counts[s], mass) for s in range(size)]
        surrogate = [Q(sum(local[s ^ t] for t in perpendicular), local_mass * len(perpendicular))
                     for s in range(size)]
        assert surrogate == [sum(true[s ^ t] for t in perpendicular) / len(perpendicular)
                             for s in range(size)]
        annihilator = set()
        for y, (a, leaves, _) in enumerate(chars):
            uncut = not (cut & leaves)
            if uncut:
                annihilator.add(y)
                uncut_counts[y] += mass
            measured = sum(v * (-1)**parity(s & y) for s, v in counts.items())
            phase = (-1)**parity((a & x) ^ (leaves & forced))
            assert measured == mass * phase * uncut
        tv = total_variation(true, surrogate)
        if annihilator <= low:
            assert tv == 0
            good += 1
        else:
            # Both laws are uniform on nested affine supports. A missing
            # independent character doubles the size of the support.
            assert tv == 1 - Q(len(annihilator & low), len(annihilator))
            assert tv >= Q(1, 2)
            rare_weight += mass
            bad += 1
        tv_sum += mass * tv
    degree = max(Counter(v for edge in edges for v in edge).values())
    one_minus_alpha = 1 - Q(1, 1 + (1 << degree))
    for y, (_, _, rank) in enumerate(chars):
        assert Q(uncut_counts[y], weight) <= one_minus_alpha**rank
    outside = [y for y in range(size) if y not in low]
    bound = sum(one_minus_alpha**chars[y][2] for y in outside)
    assert tv_sum <= rare_weight <= sum(uncut_counts[y] for y in outside) <= weight * bound
    return Q(tv_sum, weight), Q(rare_weight, weight), good, bad


def visit(tree, k, word, leaves):
    prefix = 0
    for depth in range(k):
        a, b = tree[depth, prefix]
        prefix |= parity((a & word) ^ (b & leaves)) << depth
    return prefix


def check_local_tree(n, edges, tree, k, threshold):
    # Every node normalizes the two masses from its own sparse panel.
    # The raw mass assigned to the incoming prefix can change across nodes.
    nodes = {}
    for depth in range(k):
        for prefix in range(1 << depth):
            rows = [tree[j, prefix % (1 << j)] for j in range(depth + 1)]
            chars, low, kept = lone_panel(edges, rows, threshold)
            perp = [s for s in range(2 << depth) if all(not parity(s & y) for y in low)]
            nodes[depth, prefix] = (rows, chars, low, kept, perp)

    total = errors = rare_count = fallbacks = 0
    for x in range(1 << n):
        cut, forced = edge_masks(x, edges)
        mass = 1 << cut.bit_count()
        total += mass
        eligible = [Q(1)]
        any_bad = False
        for depth in range(k):
            following = [Q(0)] * (2 << depth)
            for prefix, incoming in enumerate(eligible):
                rows, chars, low, kept, perp = nodes[depth, prefix]
                local = histogram(rows, x, cut & kept, forced & kept)
                children = (prefix, prefix + (1 << depth))
                weights = [sum(local[child ^ t] for t in perp) for child in children]
                denominator = sum(weights)
                if not denominator:
                    assert not incoming or any_bad
                    fallbacks += 1
                for child, weight in zip(children, weights):
                    following[child] = incoming * (Q(weight, denominator) if denominator else Q(1, 2))
                any_bad |= any(not (b & cut) for y, (_, b, _) in enumerate(chars) if y not in low)
            eligible = following
        true = Counter(visit(tree, k, x, z) for z in leaf_words(cut, forced))
        assert sum(eligible) == 1
        error = total_variation([Q(true[s], mass) for s in range(1 << k)], eligible)
        if any_bad:
            rare_count += mass
        else:
            assert not error
        errors += mass * error

    degree = max(Counter(v for edge in edges for v in edge).values())
    decay = 1 - Q(1, 1 + (1 << degree))
    bound = sum(decay**r for _, chars, low, _, _ in nodes.values()
                for y, (_, _, r) in enumerate(chars) if y not in low)
    assert errors <= rare_count <= total * bound
    assert bound <= 4**k * decay**(threshold + 1)
    return Q(errors, total), Q(rare_count, total), fallbacks


def check_tree(n, edges, tree, k, threshold):
    # Make one normalized adaptive process retaining the actual leaves on
    # the union of all sparse bases and drawing every other leaf freshly fair.
    panels, kept = [], 0
    for prefix in range(1 << (k - 1)):
        rows = [tree[d, prefix % (1 << d)] for d in range(k)]
        chars, low, local = lone_panel(edges, rows, threshold)
        panels.append((rows, chars, low))
        kept |= local
    outside = ((1 << len(edges)) - 1) ^ kept
    endpoints = {v for j, edge in enumerate(edges) if kept >> j & 1 for v in edge}
    assert len(endpoints) <= len(panels) * 2 * k * threshold
    total = errors = rare_count = 0
    for x in range(1 << n):
        cut, forced = edge_masks(x, edges)
        mass = 1 << cut.bit_count()
        total += mass
        true = Counter(visit(tree, k, x, z) for z in leaf_words(cut, forced))
        modified_free = cut & kept | outside
        modified = Counter(visit(tree, k, x, z)
                           for z in leaf_words(modified_free, forced & kept))
        normalized = 1 << modified_free.bit_count()
        p = [Q(true[s], mass) for s in range(1 << k)]
        q = [Q(modified[s], normalized) for s in range(1 << k)]
        assert sum(q) == 1
        any_bad = False
        for i, (rows, chars, low) in enumerate(panels):
            path_true = histogram(rows, x, cut, forced)
            path_mod = histogram(rows, x, modified_free, forced & kept)
            for s in (i, i + len(panels)):
                assert path_true[s] == true[s] and path_mod[s] == modified[s]
            bad = any((edge_mask & cut) == 0 for y, (_, edge_mask, _) in enumerate(chars) if y not in low)
            any_bad |= bad
            if not bad:
                assert all(path_true[s] * normalized == path_mod[s] * mass for s in set(path_true) | set(path_mod))
        err = total_variation(p, q)
        if any_bad:
            rare_count += mass
        else:
            assert not err
        errors += mass * err
    degree = max(Counter(v for edge in edges for v in edge).values())
    decay = 1 - Q(1, 1 + (1 << degree))
    bound = sum(decay**r for _, chars, low in panels for y, (_, _, r) in enumerate(chars) if y not in low)
    assert errors <= rare_count <= total * bound
    assert bound <= 4**k * decay**(threshold + 1)
    return Q(errors, total), Q(rare_count, total)


def main():
    # In a matching the equal-endpoint events are mutually independent, each
    # with probability 1/3. One removed character gives a sharp TV identity.
    matching = [(2*j, 2*j + 1) for j in range(5)]
    tv, rare, _, _ = check_panel(10, matching, [(0b101001, 0b11111)], 2)
    assert tv == Q(1, 2 * 3**5) and rare == 2 * tv

    edges = [(0, 1), (2, 3), (3, 4), (4, 5), (5, 0), (1, 2), (3, 5)]
    sparse = [(7, 1), (19, 2), (37, 124)]
    chars, low, _ = lone_panel(edges, sparse, 1)
    assert 3 in low and chars[3][2] == 2
    tv_mixed, _, good, bad = check_panel(6, edges, sparse, 1)
    assert tv_mixed and good and bad

    rng = Random(328145)
    panels = 0
    for size in range(1, 5):
        for _ in range(10):
            probes = [(rng.randrange(64), rng.randrange(128)) for _ in range(size)]
            for threshold in (0, 1, 2, 5):
                check_panel(6, edges, probes, threshold)
                panels += 1
    # A genuine adaptation uses the measured sparse leaf to choose the
    # next dense check. Its two paths have different kept characters.
    tree = {(0, 0): sparse[0], (1, 0): sparse[2], (1, 1): (11, 122)}
    adaptive_tv, adaptive_rare = check_tree(6, edges, tree, 2, 1)
    assert 0 < adaptive_tv <= adaptive_rare < 1
    local_tv, local_rare, fallbacks = check_local_tree(6, edges, tree, 2, 1)
    assert 0 < local_tv <= local_rare < 1
    for _ in range(12):
        tree = {(d, p): (rng.randrange(64), rng.randrange(128)) for d in range(3) for p in range(1 << d)}
        check_tree(6, edges, tree, 3, 1)
        fallbacks += check_local_tree(6, edges, tree, 3, 1)[2]
    assert fallbacks > 0
    print(f"Fixed panels={panels + 2}, adaptive trees=13, mixed-panel TV={tv_mixed}")
    print(f"Matching exceptional mass={rare}, TV={tv}; adaptive exceptional mass={adaptive_rare}, TV={adaptive_tv}")
    print(f"Normalized sequential rare mass={local_rare}, TV={local_tv}, zero-denominator controls={fallbacks}")


if __name__ == "__main__":
    main()
