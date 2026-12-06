"""Test which visible edge counts force matching on an embedded Boolean cube."""

from itertools import combinations, permutations


def hall_intervals(side, core):
    """Weights of negative supergraphs of each maximal negative embedded core."""
    if not 1 <= core <= side:
        raise ValueError("expected 1 <= core <= side")
    return tuple(
        (side - core + core * core - u * (core + 1 - u),
         side * side - u * (side + 1 - u))
        for u in range(1, (core + 1) // 2 + 1)
    )


def residue_forces_core(side, core, modulus):
    if modulus < 1:
        raise ValueError("the modulus must be positive")
    return all(lo + (side - lo) % modulus <= hi for lo, hi in hall_intervals(side, core))


def embed(word, core, side):
    graph = sum(1 << (i * side + i) for i in range(core, side))
    for i in range(core):
        for j in range(core):
            if word & (1 << (i * core + j)):
                graph |= 1 << (i * side + j)
    return graph


def permutation_masks(side):
    return [sum(1 << (i * side + j) for i, j in enumerate(order)) for order in permutations(range(side))]


def decisions(side):
    matchings = permutation_masks(side)
    return [any(graph & p == p for p in matchings) for graph in range(1 << (side * side))]


def comparable_weights(side, positive):
    """Independently propagate all matching-subgraph and nonmatching-supergraph weights."""
    yes = [1 << g.bit_count() if value else 0 for g, value in enumerate(positive)]
    no = [1 << g.bit_count() if not value else 0 for g, value in enumerate(positive)]
    limit = len(positive)
    for i in range(side * side):
        edge = 1 << i
        for block in range(0, limit, 2 * edge):
            for lower in range(block, block + edge):
                higher = lower | edge
                yes[higher] |= yes[lower]
                no[lower] |= no[higher]
    return yes, no


def check_layer_families(side):
    truth = decisions(side)
    yes, no = comparable_weights(side, truth)
    tested = 0
    for core in range(1, side + 1):
        constraints = set()
        for graph, value in enumerate(decisions(core)):
            word = embed(graph, core, side)
            constraints.add(yes[word] if value else no[word])
        intervals = [(1 << (hi + 1)) - (1 << lo) for lo, hi in hall_intervals(side, core)]
        for visible in range(1 << (side * side + 1)):
            measured = all(visible & mask for mask in constraints)
            predicted = bool(visible & (1 << side)) and all(visible & mask for mask in intervals)
            assert measured == predicted, (side, core, visible)
            tested += 1
        for modulus in range(1, side * side + 3):
            visible = sum(1 << w for w in range(side % modulus, side * side + 1, modulus))
            assert residue_forces_core(side, core, modulus) == all(visible & mask for mask in constraints)
    return tested


def witness_box(graph, core):
    """One missing Hall rectangle with shore sizes adding to core+1."""
    for mask in range(1, 1 << core):
        rows = {i for i in range(core) if mask & (1 << i)}
        missing = [j for j in range(core) if all(not (graph >> (i * core + j) & 1) for i in rows)]
        wanted = core + 1 - len(rows)
        if len(missing) >= wanted:
            return rows, set(missing[:wanted])
    return None


def two_layers(side, core, upper_weight):
    """Construct the actual comparable upper or lower graph and rescore its matchings."""
    target_permutations = permutation_masks(side)
    core_permutations = permutation_masks(core)
    successes = failures = 0
    for graph in range(1 << (core * core)):
        start = embed(graph, core, side)
        submatching = next((p for p in core_permutations if p & graph == p), None)
        if submatching is not None:
            lower = embed(submatching, core, side)
            assert lower in target_permutations and lower & start == lower and lower.bit_count() == side
            successes += 1
            continue
        rows, cols = witness_box(graph, core)
        if len(rows) <= len(cols):
            cols.update(range(core, side))
        else:
            rows.update(range(core, side))
        upper = start
        for i in range(side):
            for j in range(side):
                if upper.bit_count() < upper_weight and (i not in rows or j not in cols):
                    upper |= 1 << (i * side + j)
        assert upper.bit_count() == upper_weight and start & upper == start
        assert all(upper & p != p for p in target_permutations)
        failures += 1
    return successes, failures


def small_hall(graph, side, maximum):
    rows = [(graph >> (i * side)) & ((1 << side) - 1) for i in range(side)]
    cols = [sum(((row >> j) & 1) << i for i, row in enumerate(rows)) for j in range(side)]
    for shore in (rows, cols):
        for size in range(1, maximum + 1):
            for group in combinations(shore, size):
                neighbors = 0
                for row in group:
                    neighbors |= row
                if neighbors.bit_count() < size:
                    return False
    return True


def check_upper(side):
    total = side * side
    truth = decisions(side)
    tests = 0
    for graph, value in enumerate(truth):
        weight = graph.bit_count()
        for modulus in range(total // 2 + 1, total + 2):
            low = weight % modulus
            high = low + modulus
            # On the low layer both rails give the true Boolean matching circuit.
            # Every off-layer assignment to that circuit is allowed in the check below.
            if high > total:
                assert low == weight
                continue
            h = max((u for u in range(1, (side + 1) // 2 + 1)
                     if u * (side + 1 - u) <= total - high), default=0)
            hall = small_hall(graph, side, h)
            for low_decision in ((value,) if weight == low else (False, True)):
                output = hall and (low_decision or weight >= high)
                assert output == value, (side, graph, modulus)
                tests += 1
    return tests


def shared_not_controls(maximum):
    tests = 0
    for side in range(1, maximum + 1):
        total = side * side
        modulus = (3 * total + 3) // 4
        for weight in range(total + 1):
            low = weight % modulus
            high = low + modulus
            inverted_threshold = weight < high
            for bit in (0, 1):
                if not bit <= weight <= total - (1 - bit):
                    continue
                other_weight = weight - bit
                opposite = (inverted_threshold and other_weight >= low) or other_weight >= high
                assert opposite != bit
                tests += 1
    return tests


if __name__ == "__main__":
    for side in range(1, 5):
        print("Side, visible weight sets, dense checks", side, check_layer_families(side), check_upper(side))
    for side, core, high in ((4, 2, 12), (5, 3, 17), (6, 3, 26)):
        print("Two exact weights", side, high, "core", core, two_layers(side, core, high))
    assert residue_forces_core(5, 3, 12)
    assert not residue_forces_core(5, 3, 13)
    print("Complement rails from one shared inversion", shared_not_controls(80))
