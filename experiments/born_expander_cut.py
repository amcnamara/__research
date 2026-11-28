"""Check the shared-label and entropy bounds on the side-two XOR expander."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from math import isqrt

from sampler_cut_mixtures import balanced, codeword, cut_decoders, mgg_edges


def as_mask(bits):
    return sum(bit << i for i, bit in enumerate(bits))


def unanchored_components(n, edges, anchors):
    """Count the free component bits in the kernel of one side's observations."""
    neighbors = [set() for _ in range(n)]
    for u, v in edges:
        neighbors[u].add(v)
        neighbors[v].add(u)
    unseen = set(range(n))
    free = 0
    while unseen:
        component = {unseen.pop()}
        stack = list(component)
        while stack:
            found = neighbors[stack.pop()] & unseen
            component.update(found)
            unseen.difference_update(found)
            stack.extend(found)
        free += component.isdisjoint(anchors)
    return free


def check_clean_cut(pairs, shared_bits):
    """Recover the common labels from model projections without using row ranks."""
    neighbors = defaultdict(set)
    for left, right in pairs:
        neighbors[left].add(right)
    by_right = defaultdict(list)
    for left, rights in neighbors.items():
        by_right[frozenset(rights)].append(left)
    blocks = list(by_right.items())
    assert len(blocks) == 1 << shared_bits
    right_sets = [rights for rights, _ in blocks]
    assert sum(map(len, right_sets)) == len(set().union(*right_sets))
    assert len({(len(lefts), len(rights)) for rights, lefts in blocks}) == 1

    for bits in range(shared_bits + 1):
        rank = 1 << bits
        bin_size = len(blocks) // rank
        proposal = {}
        for start in range(0, len(blocks), bin_size):
            group = blocks[start:start + bin_size]
            lefts = [left for _, values in group for left in values]
            rights = [right for values, _ in group for right in values]
            atom = Fraction(1, rank * len(lefts) * len(rights))
            proposal.update(dict.fromkeys(product(lefts, rights), atom))
        assert sum(proposal.values()) == 1
        moment = sum(1 / proposal[pair] for pair in pairs) / len(pairs) ** 2
        assert moment == Fraction(len(blocks), rank)


def check_all_cuts():
    n = 4
    vertices = set(range(n))
    edges = mgg_edges(2)
    words = [as_mask(codeword(bits, edges)) for bits in product(range(2), repeat=n)]
    histogram = Counter()
    tradeoffs = 0
    for vertex_mask in range(1 << n):
        if not balanced(n, vertex_mask):
            continue
        left_vertices = {v for v in vertices if vertex_mask >> v & 1}
        for edge_mask in range(1 << len(edges)):
            left_edges = [edge for i, edge in enumerate(edges) if edge_mask >> i & 1]
            right_edges = [edge for i, edge in enumerate(edges) if not edge_mask >> i & 1]
            shared = (n - unanchored_components(n, left_edges, left_vertices)
                      - unanchored_components(n, right_edges, vertices - left_vertices))
            left_mask = vertex_mask | edge_mask << n
            check_clean_cut([(w & left_mask, w & ~left_mask) for w in words], shared)
            histogram[shared] += 1
            tradeoffs += shared + 1
    return sorted(histogram.items()), tradeoffs


def rational_sqrt(value):
    root = Fraction(isqrt(value.numerator), isqrt(value.denominator))
    assert root * root == value
    return root


def check_noisy_labels():
    n = 4
    edges = mgg_edges(2)
    readers = list(cut_decoders(n, edges, {0, 1}, {0, 1, 2, 3}).values())
    k = len(readers)
    assert k == 4 and {len(a) for a, _ in readers} == {1, 2}
    p = Fraction(49, 625)
    labels = Counter()
    source_size = n + len(edges)
    epsilon = Fraction(1, n ** 2)
    flagged_moment = 0
    for word in product(range(2), repeat=source_size):
        errors = sum(word[n + i] ^ word[u] ^ word[v] for i, (u, v) in enumerate(edges))
        mass = p ** errors * (1 - p) ** (len(edges) - errors) / 2 ** n
        left = as_mask(sum(word[i] for i in a) % 2 for a, _ in readers)
        right = as_mask(sum(word[i] for i in b) % 2 for _, b in readers)
        labels[left, right] += mass
        flagged = epsilon * mass
        if not any(word):
            origin_mass = mass
            flagged += 1 - epsilon
        flagged_moment += mass ** 2 / flagged
    assert sum(labels.values()) == 1
    expected_row_sum = (Fraction(31, 25) ** k) / isqrt(2 ** k)
    for a in range(2 ** k):
        for b in range(2 ** k):
            distance = (a ^ b).bit_count()
            assert labels[a, b] == p ** distance * (1 - p) ** (k - distance) / 2 ** k
        assert sum(rational_sqrt(labels[a, b]) for b in range(2 ** k)) == expected_row_sum
    expected_moment = (1 - origin_mass) / epsilon + origin_mass ** 2 / (1 - epsilon + epsilon * origin_mass)
    assert flagged_moment == expected_moment < 1 / epsilon
    return len(labels), expected_row_sum, 1 / epsilon


def sqrt_interval(value):
    """Enclose the root in rationals, including for Born atoms that vanish."""
    scale = 10 ** 12
    floor = isqrt(value.numerator * scale ** 2 // value.denominator)
    lower = Fraction(floor, scale)
    return lower, lower if lower ** 2 == value else Fraction(floor + 1, scale)


def check_three_quarters(probs, s, t):
    # The strictly positive target is proportional to [[36, 1], [1, 36]].
    # Its square-root matrix has operator norm 7/sqrt(74).
    weighted_roots = sum(weight * sqrt_interval(q)[1]
                         for weight, q in zip((6, 1, 1, 6), probs))
    schmidt_sum = s * sqrt_interval(s)[0] + t * sqrt_interval(t)[0]
    assert weighted_roots ** 3 <= 74 * 7 * schmidt_sum ** 2


def check_quantum_measurements():
    """Compare exact interfering Born probabilities with their product envelopes."""
    rotations = [(Fraction(1), Fraction(0)), (Fraction(3, 5), Fraction(4, 5)),
                 (Fraction(5, 13), Fraction(12, 13))]
    atoms = entropy_checks = 0
    for (s, t), (a, b), (c, d) in product(rotations, repeat=3):
        for phase_cosine in (1, -1, 0, Fraction(3, 5)):
            probs = []
            for (u, v), (x, y) in product(((a, b), (-b, a)), ((c, d), (-d, c))):
                first, second = s * u * x, t * v * y
                prob = first ** 2 + second ** 2 + 2 * phase_cosine * first * second
                envelope = (s * u ** 2 + t * v ** 2) * (s * x ** 2 + t * y ** 2)
                assert 0 <= prob <= envelope
                probs.append(prob)
                atoms += 1
            assert sum(probs) == 1
            check_three_quarters(probs, s, t)
            # Independent readout errors of 1/7 and 1/5 give nonprojective effects.
            flip_weights = (24, 6, 4, 1)
            noisy = [sum(q * flip_weights[i ^ j] for i, q in enumerate(probs)) / 35
                     for j in range(4)]
            assert sum(noisy) == 1
            check_three_quarters(noisy, s, t)
            entropy_checks += 2
    return atoms, entropy_checks


def main():
    u = Fraction(1, 2 ** 95)
    assert (8 - Fraction(36, 39)) ** 2 > 50
    assert Fraction(1, 2) - 256 * u > Fraction(1, 80)
    assert (Fraction(1, 2) - Fraction(1, 2 ** 46)) / 39 - 276 * u > Fraction(1, 80)
    histogram, tradeoffs = check_all_cuts()
    labels, affinity, flag_bound = check_noisy_labels()
    print(f"Cuts by shared dimension {histogram}. Verified {tradeoffs} exact clean second moments.")
    print(f"Checked {labels} noisy label pairs. Exact maximum product affinity {affinity}.")
    print(f"Flagged noisy-source second moment below {flag_bound}.")
    atoms, entropy_checks = check_quantum_measurements()
    print(f"Checked {atoms} exact Born probabilities, {entropy_checks} order-3/4 inequalities and the physical exponents.")


if __name__ == "__main__":
    main()
