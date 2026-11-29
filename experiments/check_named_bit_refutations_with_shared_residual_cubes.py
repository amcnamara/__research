"""Check finite prices, full pin localization, and a DAG with exponential path reuse."""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations, product
from math import comb
from random import Random

from check_sat_loss_at_five_row_junctions import literal_masks, loss, print_native
from named_bit_refutations_with_shared_residual_cubes import (
    Cube, merging_refutation, overlap_price, parallel_parity_paths, project_pins,
)
from zero_loss_moments_on_the_printed_five_row_source import (
    degree_four_table, lift_word, petersen_blocks, spin_maps,
)


def where(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length()-1
        mask ^= bit


def price_controls():
    stats = Counter()
    assert 4**15 < 2**7*3**15
    for q in range(1, 17):
        for w in range(q+1):
            wide = (1 << w)-1
            for t in range(q+1):
                for theta in (Fraction(1, 2), Fraction(3, 4)):
                    price = overlap_price(q, w, t, theta)
                    bound = (1-(1-theta)*w/q)**t
                    assert price <= bound
                    stats["exact overlap inequalities"] += 1
                    if q <= 8:
                        draws = (sum(1 << j for j in pick) for pick in combinations(range(q), t))
                        exact = sum(theta**((mask & wide).bit_count()) for mask in draws)/comb(q, t)
                        assert price == exact
                        stats["subset pool terms"] += comb(q, t)
    # Draw the *values* of the restrictions from an affine, nonproduct law as well.
    q = 6
    population = [x for x in range(1 << q) if (x & 7).bit_count() % 2 == 0
                  and (x >> 3).bit_count() % 2 == 0]
    for large in range(1 << q):
        pattern = large & 45
        for t in range(q+1):
            good = 0
            for pick in combinations(range(q), t):
                fixed = sum(1 << j for j in pick)
                good += sum(((x ^ pattern) & fixed & large) == 0 for x in population)
            probability = Fraction(good, len(population)*comb(q, t))
            assert probability <= overlap_price(q, large.bit_count(), t, Fraction(3, 4))
            stats["nonproduct survival probabilities"] += 1
    for k in range(1, 35):
        for d in range(k):
            r = k-d+1
            assert max(t*(r-t) for t in range(r+1)) == r*r//4
            stats["integer restriction budgets"] += 1
    return stats


def level_and_pin_controls():
    stats = Counter()
    shapes = {1: Counter({0: 1})}
    for leaves in range(2, 15):
        ranks = Counter()
        for a in range(1, leaves):
            for i, ni in shapes[a].items():
                for j, nj in shapes[leaves-a].items():
                    threats = [i, j, 1+min(i, j)]
                    level = max(threats)
                    assert level == max(i, j)+(i == j) and 1 << level <= leaves
                    ranks[level] += ni*nj
                    stats["one-sided and two-sided rank cases"] += len(threats)
        assert sum(ranks.values()) == comb(2*leaves-2, leaves-1)//leaves
        stats["ordered tree shapes"] += sum(ranks.values())
        shapes[leaves] = ranks
    scopes = petersen_blocks()
    moments, labels = degree_four_table(scopes, [-1]+[1]*9)
    for b in (1, -1):
        # Append a genuinely deterministic named spin to a nonglobal positive degree-four table.
        for size in range(5):
            for old in combinations(range(15), size):
                mask = sum(1 << j for j in old)
                for contains_pin in range(2):
                    if max(size+contains_pin, size+1-contains_pin) <= 4:
                        exp = b**contains_pin * moments.get(mask, 0)
                        rotated = b**(1-contains_pin) * moments.get(mask, 0)
                        assert rotated == b*exp
                        stats["deterministic full-degree multipliers"] += 1
    for j in range(15):
        for sign in (-1, 1):
            bit = 1 << j
            for a, b in product([0]+[1 << v for v in range(15)], repeat=2):
                # The new degree-two Gram is the squared, normalized affine pin projection.
                def gram(u, v):
                    i, left = labels[u]
                    j, right = labels[v]
                    return left*right*int(i == j)
                polarized = (gram(a, b)+sign*gram(a ^ bit, b)+sign*gram(a, b ^ bit)
                             +gram(a ^ bit, b ^ bit))
                direct = moments.get(a ^ b, 0)+sign*moments.get(a ^ b ^ bit, 0)
                assert polarized == 2*direct
                stats["positive conditional Gram entries"] += 1
    return stats


def actual_merges():
    stats = Counter()
    for length in (1, 2, 3, 7, 16, 32):
        rows, states, root, levels = merging_refutation(length)
        paired, _, _, _, _, _ = parallel_parity_paths(length, negative=False)
        q = 3*length+4
        @cache
        def paths(i):
            node = states[i]
            if node.query is None:
                assert node.leaf_rows
                local = node.cube.mask
                for r in node.leaf_rows:
                    local |= sum(1 << (abs(v)-1) for v in rows[r])
                free = list(where(local & ~node.cube.mask))
                for bits in product(range(2), repeat=len(free)):
                    word = node.cube.bits | sum(b << v for b, v in zip(bits, free))
                    assert any(not any(((word >> (abs(lit)-1)) & 1) ^ (lit < 0) for lit in rows[r])
                               for r in node.leaf_rows)
                    stats["literal leaf tests"] += 1
                return 1
            assert len(node.successors) == 2
            total = 0
            for b, child in enumerate(node.successors):
                branch = node.cube.pin(node.query, b)
                assert branch is not None and branch.implies(states[child].cube)
                stats["checked forgetting edges"] += 1
                total += paths(child)
            return total
        assert paths(root) == 10*(1 << length)-6
        assert paths.cache_info().currsize == len(states) == 18*length+7
        assert max(n.cube.mask.bit_count() for n in states) == 5
        # Count histories reaching each of the two different retained endpoint states.
        counts = Counter({levels[0][0]: 1, levels[0][1]: 1})
        for old, new in zip(levels, levels[1:]):
            counts = Counter({node: sum(counts[x] for x in old) for node in new})
        assert list(counts.values()) == [1 << length]*2
        stats["distinct proof states"] += len(states)
        stats["unfolded leaves"] += paths(root)
        if length <= 2:
            original_masks = literal_masks(rows)
            yes_masks = literal_masks(paired)
            for x in range(1 << q):
                current = root
                while states[current].query is not None:
                    node = states[current]
                    current = node.successors[(x >> node.query) & 1]
                node = states[current]
                assert node.cube.accepts(x)
                assert loss([original_masks[r] for r in node.leaf_rows], x) > 0
                stats["literal source runs"] += 1
            assert sum(loss(yes_masks, x) == 0 for x in range(1 << q)) == 1 << (length+3)
            for source in (rows, paired):
                source_masks = literal_masks(source)
                for decorated in (False, True):
                    _, _, groups = print_native(source, decorated)
                    native = literal_masks([r for group in groups for r in group])
                    for x in range(1 << q):
                        full = lift_word(source, x, decorated, 0, False)
                        assert loss(native, full) == loss(source_masks, x)
                        stats["literal physical rows"] += len(native)
    return stats


def physical_projections():
    rng = Random(807)
    stats = Counter()
    rows, _, _, _, _, _ = parallel_parity_paths(2)
    for decorated, anchor in product((False, True), range(2)):
        maps = spin_maps(rows, decorated, anchor)
        _, _, groups = print_native(rows, decorated)
        assert max(len({abs(v) for row in block for v in row}) for block in groups) <= 20
        for i in range(128):
            word = rng.randrange(1 << 10)
            lifted = lift_word(rows, word, decorated, anchor, True)
            queried = rng.sample(range(len(maps)), i % 11)
            raw_bits = lifted if i % 3 else rng.getrandbits(len(maps))
            mask = sum(1 << name for name in queried)
            cube = Cube(mask, mask & raw_bits)
            projected = project_pins(cube, maps)
            for x in range(1 << 10):
                actual = all((((x & maps[j][0]).bit_count() & 1) ^ (maps[j][1] < 0))
                             == ((cube.bits >> j) & 1) for j in queried)
                assert actual == (projected is not None and projected.accepts(x))
                stats["signed physical cube preimages"] += 1
    return stats


def incoming_conditioning():
    stats = Counter()
    rows, _, u, v, digits, pads = parallel_parity_paths(2, negative=False)
    words = []
    for start, repeated, z, w in product(range(2), repeat=4):
        path = (start, start ^ repeated, start)
        bits = list(zip(u, path))+list(zip(v, path))+list(zip(digits, (repeated, repeated)))+list(zip(pads, (z, w)))
        word = sum(value << j for j, value in bits)
        assert loss(literal_masks(rows), word) == 0
        words.append(word)
    for retained, first in product(range(2), repeat=2):
        def bit(x, j):
            return (x >> j) & 1
        pooled = [x for x in words if bit(x, u[1]) == bit(x, v[1]) == retained]
        history = [x for x in pooled if bit(x, digits[0]) == first]
        assert {bit(x, digits[1]) for x in history} == {first}
        assert 2*sum(bit(x, digits[1]) for x in pooled) == len(pooled)
        stats["incompatible incoming future laws"] += 1
    # Two inspected names can be forgotten on paths into different predecessor states.
    # Both predecessor labels may then send identical answer atoms to the same suffix.
    source, states, root, _ = merging_refutation(2)
    a, b = states[root].successors
    raw = Cube()
    seen = Counter()
    for old_answer in (0, 1):
        old = raw.pin(pads[0], old_answer)
        assert old.implies(raw)
        for new_answer, successor in enumerate((a, b)):
            edge = raw.pin(states[root].query, new_answer)
            assert edge.implies(states[successor].cube)
            seen[(successor, edge)] += 1
    assert set(seen.values()) == {2}
    stats["identical incoming answer atoms"] += len(seen)
    return stats


if __name__ == "__main__":
    print("Finite restriction prices", price_controls(), flush=True)
    print("Tree ranks and signed conditional Gram forms", level_and_pin_controls(), flush=True)
    print("Parallel parity accumulators and their actual native rows", actual_merges(), flush=True)
    print("Native names under both affine sections", physical_projections(), flush=True)
    print("Different incoming futures and overlapping merge labels", incoming_conditioning(), flush=True)
