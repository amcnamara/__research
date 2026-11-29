"""Five-way sampling of flat complementary ternary clauses and a sharp clique example."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import prod

from check_sat_loss_at_five_row_junctions import BITS, literal_masks, print_native


OCTAHEDRON = ((1, 2, 3), (1, -2, 4), (1, -3, 6), (1, -4, -6),
              (2, -3, 5), (2, 4, -5), (3, 5, 6), (4, 5, -6))


def opposite(row):
    return tuple(-v for v in row)


def conflicts(left, right):
    return any(-v in right for v in left)


def false_rows(masks, word):
    return tuple(i for i, (positive, negative) in enumerate(masks)
                 if not (positive & word) and negative & word == negative)


def five_row_law(faces, weights):
    """Enumerate both triangle directions and all conditional partner choices."""
    total = sum(weights)
    rows = tuple(faces) + tuple(map(opposite, faces))
    size = len(faces)
    law = Counter()
    repeated_partner = 0
    for i, center in enumerate(faces):
        for oriented in (center, center[::-1]):
            choices = []
            for left, right in zip(oriented, oriented[1:] + oriented[:1]):
                allowed = [j for j, row in enumerate(rows) if left in row and -right in row]
                opposite_mass = sum(weights[j % size] for j in allowed)
                same_mass = sum(weights[j % size] for j, row in enumerate(rows)
                                if left in row and right in row)
                assert opposite_mass == same_mass > 0
                choices.append([(j, Fraction(weights[j % size], opposite_mass))
                                for j in allowed])
            for selection in product(*choices):
                partners = tuple(j for j, _ in selection)
                if len({j % size for j in partners}) < 3:
                    repeated_partner += 1
                indices = (i, i + size, *partners)
                assert len(set(indices)) == 5
                assert all(conflicts(rows[a], rows[b]) for a, b in combinations(indices, 2))
                law[tuple(sorted(indices))] += (
                    Fraction(weights[i], 2 * total) * prod(p for _, p in selection))
    assert sum(law.values()) == 1
    for j in range(len(rows)):
        inclusion = sum(p for indices, p in law.items() if j in indices)
        assert inclusion / 5 == Fraction(weights[j % size], 2 * total)
    masks = literal_masks(rows)
    for word in range(1 << max(abs(v) for row in rows for v in row)):
        bad = set(false_rows(masks, word))
        assert sum(p for indices, p in law.items() if bad.intersection(indices)) == Fraction(5, 8)
    return len(law), repeated_partner


def native_dual_law(rows, decorated):
    """Realize, then score, every two-block outcome under the fair dual law."""
    anchor, last, blocks = print_native(rows, decorated)
    step = 7 if decorated else 5
    block_size = 3 * step + 4
    all_masks = literal_masks([row for block in blocks for row in block])
    outcomes = Counter()
    for raw in range(1 << (anchor - 1)):
        false_blocks = false_rows(literal_masks(rows), raw)
        assert len(false_blocks) == 2
        for start in BITS:
            base = raw | (start << (anchor - 1))
            false_options = []
            for i, (row, block) in enumerate(zip(rows, blocks)):
                true_steps = [j for j, literal in enumerate(row)
                              if (raw >> (abs(literal) - 1) & 1) ^ (literal < 0)]
                choices = range(5) if not true_steps else [true_steps[0]]
                options = []
                for jump in choices:
                    private = 0
                    left = start
                    for j in range(3):
                        right = start ^ (jump <= j)
                        target = abs(block[step*j][1])
                        # The work bit is 1, helper 0 and optional triangle
                        # bit the complement of the preceding path vertex.
                        private |= right << (target - 1) | 1 << target
                        if decorated:
                            private |= (1 - left) << (target + 2)
                        left = right
                    pad = abs(block[3*step][2])
                    private |= (jump == 4) << (pad - 1)
                    if true_steps:
                        base |= private
                    else:
                        local = jump*step + start if jump < 3 else 3*step + 2*(jump-3) + start
                        options.append((private, i * block_size + local))
                if not true_steps:
                    false_options.append(options)
            for (word1, label1), (word2, label2) in product(*false_options):
                full_word = base | word1 | word2
                assert full_word.bit_length() <= last
                assert false_rows(all_masks, full_word) == (label1, label2)
                outcomes[label1] += 1
                outcomes[label2] += 1
    assert len(outcomes) == 10 * len(rows) and set(outcomes.values()) == {40}
    return sum(outcomes.values()) // 2, block_size * len(blocks)


def octahedral_menu_bound():
    rows = OCTAHEDRON + tuple(map(opposite, OCTAHEDRON))
    masks = literal_masks(rows)
    bad = [set(false_rows(masks, word)) for word in range(64)]
    assert {len(pair) for pair in bad} == {2}
    overlap = Counter(tuple(sorted(pair)) for pair in bad)
    clique_sizes = Counter()
    # For a fixed anchor, counts r_i lie in [0,5]; raw word plus the
    # independently selected labels incur duplicate-hit numerator
    # sum_{i<j} overlap[i,j] r_i r_j. At fixed sum, transferring units
    # between two counts is concave. Some minimizer has at most one
    # count strictly between 0 and 5, so subset enumeration is exact.
    minimum = {}
    for mask in range(1 << len(rows)):
        selected = [j for j in range(len(rows)) if mask >> j & 1]
        cost = sum(overlap[i, j] for i, j in combinations(selected, 2))
        if cost == 0:
            clique_sizes[len(selected)] += 1
        budget = 5 * len(selected)
        if budget > 51:
            continue
        minimum[budget] = min(minimum.get(budget, 10**9), 25 * cost)
        extension = min(sum(overlap[tuple(sorted((i, j)))] for i in selected)
                        for j in range(len(rows)) if not (mask >> j & 1))
        for extra in range(1, 5):
            k = budget + extra
            minimum[k] = min(minimum.get(k, 10**9), 25 * cost + 5 * extra * extension)
    assert clique_sizes == {0: 1, 1: 16, 2: 80, 3: 160, 4: 120, 5: 16}
    penalties = [minimum[k] + minimum[51-k] for k in range(52)]
    assert min(penalties) == 10 and penalties[25:27] == [10, 10]
    upper = Fraction(51, 80) - Fraction(min(penalties), 2 * 64 * 25)
    assert upper == Fraction(203, 320)
    return dict(sorted(clique_sizes.items())), upper


if __name__ == "__main__":
    for faces, weights in (
        (OCTAHEDRON, [1] * 8),
        # All four antipodal pairs share a scope. Satellite choices can
        # use both rows of the same pair, and still name five distinct rows.
        (OCTAHEDRON + ((1, 2, 3), (1, 2, -3), (1, -2, 3), (1, -2, -3)),
         [3] * 8 + [2] * 4),
    ):
        count, repeated = five_row_law(faces, weights)
        assert bool(repeated) == (len(faces) > 8)
        print("Weighted five-cliques, repeated partner choices:", count, repeated)
    print("Octahedron clique counts and exact fair-law optimum for K=51:", octahedral_menu_bound())
    for mode in (False, True):
        rows = OCTAHEDRON + tuple(map(opposite, OCTAHEDRON))
        print("Decorated, fair-law words, native rows:", mode, *native_dual_law(rows, mode))
