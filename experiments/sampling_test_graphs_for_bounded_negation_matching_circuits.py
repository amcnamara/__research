"""A circuit-independent distribution of labelled, complete bipartite adjacency inputs."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations
from math import isqrt
from random import Random

from check_first_negation_on_total_bipartite_matching import direct_sum, install, rank_by_augmentation
from check_residue_and_shared_inverters_on_clique_permissions import layer_inverter, thresholds
from check_shared_negations_on_matching_products import negations, pack, program_for
from circuit_degrees_on_a_linear_sketch_syndrome import Circuit
from located_permissions_in_matching_and_clique_circuits import substitute


def sizes(base, depth):
    if base < 3 or depth < 0:
        raise ValueError("expected a base of at least three vertices per shore and a nonnegative depth")
    sequence = [base]
    for _ in range(depth):
        m = sequence[-1]
        sequence.append(2 * m + isqrt(base * m - 1) + 1)
    return sequence


def fitted_sizes(side, depth):
    if sizes(3, depth)[-1] > side:
        raise ValueError("side is too small for this recursion depth")
    low, high = 3, side + 1
    while low + 1 < high:
        mid = (low + high) // 2
        if sizes(mid, depth)[-1] <= side:
            low = mid
        else:
            high = mid
    return sizes(low, depth)


def permutation_graph(order):
    return sum(1 << (len(order) * i + j) for i, j in enumerate(order))


def balanced_cover(side, row_cover, col_cover):
    """All edges meeting the cover, plus the unused names of a fixed maximum matching."""
    r = len(row_cover)
    if len(col_cover) != r or 2 * r > side:
        raise ValueError("a balanced cover needs disjoint partners on both opposite shores")
    remaining_rows = sorted(set(range(side)) - set(row_cover))
    remaining_cols = sorted(set(range(side)) - set(col_cover))
    col_mask = sum(1 << j for j in col_cover)
    full = (1 << side) - 1
    graph = sum((full if i in row_cover else col_mask) << (side * i) for i in range(side))
    return graph, remaining_rows[r:], remaining_cols[r:]


def draw_base(side, rng):
    tag = rng.randrange(4)
    if tag == 0:
        return 0, False
    if tag == 1:
        return (1 << (side * side)) - 1, True
    if tag == 2:
        return permutation_graph(rng.sample(range(side), side)), True
    r = max(1, side // 4)
    graph, _, _ = balanced_cover(side, rng.sample(range(side), r), rng.sample(range(side), r))
    return graph, False


def extend(m, k, anchor, positive, word):
    if positive:
        return direct_sum([(m, word), (k, anchor[0])])[1]
    graph, rows, cols = anchor
    installed = install(graph, k, rows, cols, word, m)
    return direct_sum([(m, (1 << (m * m)) - 1), (k, installed)])[1]


def draw_graph(side, depth, rng, *, base_draw=draw_base):
    """Return a row-major adjacency mask and its actual matching label. No circuit input."""
    sequence = fitted_sizes(side, depth)
    word, label = base_draw(sequence[0], rng)
    for m, total in zip(sequence, sequence[1:]):
        k = total - m
        positive = bool(rng.randrange(2))
        if positive:
            anchor = (permutation_graph(rng.sample(range(k), k)), (), ())
        else:
            r = (k - m) // 2
            anchor = balanced_cover(k, rng.sample(range(k), r), rng.sample(range(k), r))
        word = extend(m, k, anchor, positive, word)
    extra = side - sequence[-1]
    if extra:
        word = direct_sum([(sequence[-1], word), (extra, permutation_graph(range(extra)))])[1]
    return word, label


def draw_all_depths(side, rng):
    """One distribution per input side, including all feasible fixed-budget tests."""
    if side < 3:
        raise ValueError("expected at least three vertices per shore")
    depth = 0
    while sizes(3, depth + 1)[-1] <= side:
        depth += 1
    return draw_graph(side, rng.randrange(depth + 1), rng)


def supported_edge_counts(side, depth):
    sequence = fitted_sizes(side, depth)
    s = sequence[0]
    r = max(1, s // 4)
    weights = [0, s, 2 * s * r - r * r, s * s]
    for m, total in zip(sequence, sequence[1:]):
        k = total - m
        r = (k - m) // 2
        shift = m * m + 2 * k * r - r * r + k - 2 * r - m
        assert k + m * m < shift
        weights = [k + w for w in weights] + [shift + w for w in weights]
    pad = side - sequence[-1]
    return [pad + w for w in weights]


def symmetric_program(side, depth, exact):
    """On the sampled support return all positive runs, or just the full-base runs."""
    weights = supported_edge_counts(side, depth)
    starts = weights[1::2] if exact else weights[3::4]
    stops = weights[2::2] if exact else weights[4::4]
    circuit = Circuit(side * side)
    events = thresholds(circuit, range(circuit.inputs))
    terms = [events[starts[-1]]]
    if stops:
        flags = [events[upper] for upper in stops]
        inverter, outputs = layer_inverter(len(flags), list(range(len(flags) + 1)))
        for lower, output in zip(starts[:-1], outputs, strict=True):
            negative = substitute(circuit, (inverter, output), flags)
            terms.append(circuit.gate(8, (events[lower], negative)))
    return circuit, circuit.fold(14, terms, 0)


def weight_controls():
    words = evaluations = 0
    rng = Random(91104)
    for side, depth in ((3, 0), (5, 0), (9, 1), (12, 1), (24, 2)):
        weights = supported_edge_counts(side, depth)
        assert len(weights) == len(set(weights)) == 4 << depth and weights == sorted(weights)
        # The symmetric reader is constant on a weight layer. Literal chain representatives
        # also price its choices on every intervening weight of the full Boolean cube.
        samples = [(1 << w) - 1 for w in range(side * side + 1)]
        for exact in (False, True):
            circuit, output = symmetric_program(side, depth, exact)
            assert len(negations(circuit)) == depth + int(exact)
            values = circuit.evaluate(pack(samples, circuit.inputs), (1 << len(samples)) - 1)[output]
            measured = [(values >> w) & 1 for w in weights]
            errors = sum(actual != (i % 2) for i, actual in enumerate(measured))
            assert errors == (0 if exact else 1 << depth)
            evaluations += len(samples)
        labels = {w: bool(i % 2) for i, w in enumerate(weights)}
        for _ in range(100):
            g, value = draw_graph(side, depth, rng)
            assert value == labels[g.bit_count()]
            h, value = draw_all_depths(side, rng)
            assert value == (rank_by_augmentation(side, h) == side)
            words += 2
    return words, evaluations


def base_distribution(side):
    weights = Counter()
    weights[(0, False)] += Fraction(1, 4)
    weights[((1 << (side * side)) - 1, True)] += Fraction(1, 4)
    perms = list(permutations(range(side)))
    for p in perms:
        weights[(permutation_graph(p), True)] += Fraction(1, 4 * len(perms))
    r = max(1, side // 4)
    subsets = list(combinations(range(side), r))
    for rows in subsets:
        for cols in subsets:
            graph, _, _ = balanced_cover(side, rows, cols)
            weights[(graph, False)] += Fraction(1, 4 * len(subsets) ** 2)
    assert sum(weights.values()) == 1
    return weights


def exact_independence_control():
    m, k = 3, 6
    child = base_distribution(m)
    perms = list(permutations(range(k)))
    anchors = [((permutation_graph(p), (), ()), True, Fraction(1, 2 * len(perms))) for p in perms]
    r = (k - m) // 2
    subsets = list(combinations(range(k), r))
    for rows in subsets:
        for cols in subsets:
            anchors.append((balanced_cover(k, rows, cols), False, Fraction(1, 2 * len(subsets) ** 2)))

    # The monotone input of a model first NOT is X_00 AND Z_00. Its calibrated value is Z_00.
    joint = Counter()
    wrong_filter = Counter()
    cases = 0
    side = m + k
    old_z_edge = 1 << (side * m + m)
    for anchor, positive, weight in anchors:
        calibrated = bool(anchor[0] & 1)
        killed_by_anchor = calibrated != positive
        for item, probability in child.items():
            graph, label = item
            actual = extend(m, k, anchor, positive, graph)
            assert (rank_by_augmentation(side, actual) == side) == label
            value = bool(actual & 1 and actual & old_z_edge)
            if killed_by_anchor:
                assert calibrated == value
                joint[item] += weight * probability
            if positive and calibrated and not value:
                wrong_filter[item] += weight * probability
            cases += 1
    accepted = sum(joint.values())
    assert 0 < accepted < 1 and all(joint[item] == accepted * p for item, p in child.items())
    assert sum(wrong_filter.values()) > 0 and all(not (graph & 1) for graph, _ in wrong_filter)
    assert any(graph & 1 for graph, _ in child)
    return cases, len(anchors), len(child), accepted, sum(wrong_filter.values())


def upper_complement_control():
    weights = base_distribution(4)
    raw_error = anchored_error = Fraction(0)
    for (word, label), weight in weights.items():
        guess = word.bit_count() <= 4
        if guess != label:
            anchored_error += weight
            if word not in (0, (1 << 16) - 1):
                raw_error += weight
    assert raw_error == 0 and anchored_error == Fraction(1, 2)
    return len(weights), raw_error, anchored_error


def test_actual_circuit():
    rng = Random(822971)
    side, depth = 9, 1
    draws = [draw_graph(side, depth, rng) for _ in range(512)]
    assert all((rank_by_augmentation(side, graph) == side) == label for graph, label in draws)
    # Earlier one-NOT reader for the two interior weights and empty/complete anchors.
    circuit, outputs = program_for(side, 1, side, side * (side - 1), indexed=False)
    assert len(negations(circuit)) == 1
    rows = [word for word, _ in draws]
    values = circuit.evaluate(pack(rows, circuit.inputs), (1 << len(draws)) - 1)
    measured = Counter((label, bool(values[outputs[0]] >> i & 1)) for i, (_, label) in enumerate(draws))
    assert sum(n for (label, got), n in measured.items() if label != got) > 0
    return len(circuit.gates), sorted(measured.items())


def sampled_rank_checks():
    rng = Random(90177)
    cases = padded = 0
    for base in (3, 4, 7):
        for depth in range(4):
            n = sizes(base, depth)[-1]
            for side in (n, n + 1, n + 3):
                actual = fitted_sizes(side, depth)[-1]
                labels = []
                for _ in range(24):
                    graph, label = draw_graph(side, depth, rng)
                    assert graph.bit_length() <= side * side
                    assert (rank_by_augmentation(side, graph) == side) == label
                    labels.append(label)
                    cases += 1
                    padded += actual < side
                assert any(labels) and not all(labels)
    return cases, padded


if __name__ == "__main__":
    print("full graphs, anchors, child atoms, good mass and biased-filter mass", exact_independence_control())
    print("base support and complemented threshold errors", upper_complement_control())
    print("literal one-NOT circuit and labelled comparison counts", test_actual_circuit())
    print("complete generated rank labels and nontrivial identity pads", sampled_rank_checks())
    print("budget-specific and mixed-budget words, literal symmetric circuit evaluations", weight_controls())
