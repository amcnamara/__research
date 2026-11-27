"""Exact finite controls for rounding tree-Markov labels against a weighted verifier."""

from fractions import Fraction as F
from itertools import product
from math import comb, prod


def weighted_separator(parents, loads, threshold):
    """The indices are in a topological order, with a negative parent at each root."""
    pending = list(loads)
    marked = []
    for site in reversed(range(len(parents))):
        if pending[site] > threshold:
            marked.append(site)
        elif parents[site] >= 0:
            pending[parents[site]] += pending[site]
    return tuple(sorted(marked))


def components(parents, removed):
    group = {}
    members = {}
    for site, parent in enumerate(parents):
        if site not in removed:
            root = group.get(parent, site)
            group[site] = root
            members.setdefault(root, []).append(site)
    return tuple(members.values())


def check_separator():
    trials = 0
    for n in range(1, 7):
        for parents in product(*(range(-1, i) for i in range(n))):
            for loads in ((1,) * n, tuple(i % 3 for i in range(n)),
                          (5,) + (0,) * (n - 1)):
                for threshold in (F(1), F(3, 2), F(3)):
                    selected = weighted_separator(parents, loads, threshold)
                    assert not selected or len(selected) * threshold < sum(loads)
                    for sites in components(parents, selected):
                        assert sum(loads[i] for i in sites) <= threshold
                    trials += 1
    return trials


def mass(parents, tables, pins):
    """Upward tree messages for the joint probability of arbitrary label pins."""
    count = len(tables[0][0])
    pending = [[int(site not in pins or pins[site] == value) for value in range(count)]
               for site in range(len(parents))]
    answer = F(1)
    for site in reversed(range(len(parents))):
        factors = [sum(p * msg for p, msg in zip(row, pending[site]))
                   for row in tables[site]]
        parent = parents[site]
        if parent < 0:
            answer *= factors[0]
        else:
            for value in range(count):
                pending[parent][value] *= factors[value]
    return answer


def loss(tests, word):
    return sum(weight for i, j, forbidden, weight in tests
               if (word[i], word[j]) in forbidden)


def conditional_loss(parents, tables, tests, pins):
    evidence = mass(parents, tables, pins)
    if not evidence:
        return None
    numerator = F(0)
    for i, j, forbidden, weight in tests:
        for a, b in forbidden:
            if i == j and a != b:
                continue
            if pins.get(i, a) == a and pins.get(j, b) == b:
                numerator += weight * mass(parents, tables, {**pins, i: a, j: b})
    return numerator / evidence


def check_repeated_endpoint():
    fair = ((F(1, 2), F(1, 2)),)
    asymmetric = ((F(3, 4), F(1, 4)), (F(1, 2), F(1, 2)))
    off_diagonal_test = ((0, 0, {(0, 1)}, 1),)
    assert conditional_loss((-1,), (fair,), off_diagonal_test, {}) == 0
    pairs = list(product(range(2), repeat=2))
    words = {word: F(1, 2) * asymmetric[word[0]][word[1]] for word in pairs}
    checked = 0
    for mask in range(1 << len(pairs)):
        forbidden = {pair for k, pair in enumerate(pairs) if (mask >> k) & 1}
        for site in (0, 1):
            tests = ((site, site, forbidden, 3),)
            for length in (0, 1, 2):
                for prefix in product(range(2), repeat=length):
                    selected = {w: p for w, p in words.items() if w[:length] == prefix}
                    total = sum(selected.values())
                    expected = sum(p * loss(tests, w) for w, p in selected.items()) / total
                    pins = dict(enumerate(prefix))
                    assert conditional_loss((-1, 0), (fair, asymmetric), tests, pins) == expected
                    checked += 1
    return checked


def check_tree_calculus():
    parents = (-1, 0, 0, 1, -1, 4)
    q = 3
    root = ((F(1, 6), F(1, 3), F(1, 2)),)
    copy = tuple(tuple(F(a == b) for b in range(q)) for a in range(q))
    noise = ((F(1, 2), F(1, 3), F(1, 6)), (F(0), F(1, 4), F(3, 4)),
             (F(1, 5), F(4, 5), F(0)))
    tables = (root, copy, noise, noise, root, copy)
    pairs = set(product(range(q), repeat=2))
    tests = ((2, 3, {(0, 1), (2, 2)}, 4), (3, 5, {(1, 0), (0, 0)}, 7),
             (0, 2, {(1, 2)}, 1), (1, 5, pairs - {(0, 1), (2, 2)}, 2))
    words = {}
    for word in product(range(q), repeat=len(parents)):
        prob = prod(tables[i][word[p] if p >= 0 else 0][word[i]]
                    for i, p in enumerate(parents))
        if prob:
            words[word] = prob
    assert sum(words.values()) == 1
    loads = [0] * len(parents)
    for i, j, _, weight in tests:
        loads[i] += weight
        loads[j] += weight
    selected = weighted_separator(parents, loads, F(sum(loads), 4))
    checked = 0
    forbidden_pins = 0
    for pattern in product(range(q), repeat=len(selected)):
        pins = dict(zip(selected, pattern))
        # Check arbitrary prefix refinements, including a deterministic-edge conflict.
        for extra in ({}, {0: 0, 1: 2}, {2: 0, 3: 1}, {4: 1}):
            evidence = {**pins, **extra}
            matching = {w: p for w, p in words.items()
                        if all(w[i] == a for i, a in evidence.items())}
            total = sum(matching.values())
            assert mass(parents, tables, evidence) == total
            mean = conditional_loss(parents, tables, tests, evidence)
            if total:
                assert mean == sum(p * loss(tests, w) for w, p in matching.items()) / total
            else:
                assert mean is None
                forbidden_pins += 1
            checked += 1
        mean = conditional_loss(parents, tables, tests, pins)
        if mean is None:
            continue
        for site in range(len(parents)):
            if site in pins:
                continue
            choices = [(conditional_loss(parents, tables, tests, {**pins, site: value}), value)
                       for value in range(q)]
            best, value = min(pair for pair in choices if pair[0] is not None)
            assert best <= mean
            pins[site] = value
            mean = best
        word = tuple(pins[i] for i in range(len(parents)))
        assert word in words and loss(tests, word) == mean
    assert forbidden_pins
    return checked, forbidden_pins


def binomial_tail(n, p, cutoff):
    return sum(comb(n, k) * p**k * (1 - p)**(n - k) for k in range(cutoff + 1))


def check_correlated_star():
    # A hidden root biases every leaf simultaneously. Native tests pair siblings.
    m = 64
    parents = (-1,) + (0,) * (2 * m)
    tests = tuple((2 * j + 1, 2 * j + 2, {(0, 0), (0, 1), (1, 0)}, 1) for j in range(m))
    loads = (0,) + (1,) * (2 * m)
    k = 48
    assert weighted_separator(parents, loads, F(m, k)) == (0,)
    root = (F(7, 8), F(1, 8))
    leaf_one = (F(1, 16), F(15, 16))
    fail = tuple(1 - p * p for p in leaf_one)
    means = tuple(m * f for f in fail)
    gamma, epsilon = F(1, 2), F(1, 4)
    threshold = (gamma - epsilon) * m
    assert sum(p * mean for p, mean in zip(root, means)) > gamma * m
    tails = tuple(binomial_tail(m, f, int(threshold)) for f in fail)
    robust = sum(p * tail for p, tail in zip(root, tails))
    assert tails[0] < F(1, 16) < robust < tails[1]
    # Verify the soundness of the concentration comparison entirely with rationals.
    # For k=48 and p>=1/16 it suffices that log(16)<3, i.e. exp(3)>16.
    assert sum(F(3**j, prod(range(1, j + 1))) for j in range(5)) > 16
    assert k * epsilon**2 == 3
    assert sum(l * l for l in loads[1:]) <= F(2 * m * m, k)
    # Condition on both possible root labels. Given either, every supported next
    # value 1 maximizes each remaining test's probability of accepting both leaves.
    for root_value in (0, 1):
        p = leaf_one[root_value]
        current = means[root_value]
        word = [root_value] + [None] * (2 * m)
        for j in range(m):
            left, right = 2 * j + 1, 2 * j + 2
            for site, acceptance_before, acceptance_after in ((left, p * p, p), (right, p, F(1))):
                new = current + acceptance_before - acceptance_after
                zero_branch = current + acceptance_before
                assert (1 - p) * zero_branch + p * new == current and new <= current
                word[site] = 1
                current = new
        assert current == loss(tests, word) == 0
    return robust, sum(p * mean for p, mean in zip(root, means))


if __name__ == "__main__":
    partitions = check_separator()
    means, unsupported = check_tree_calculus()
    loops = check_repeated_endpoint()
    robust, mean = check_correlated_star()
    print(f"{partitions} weighted forest separators; {means} exact pinned means "
          f"including {unsupported} unsupported pin sets.")
    print(f"{loops} exact loop and unary losses under prefixes.")
    print(f"Correlated star: unconditional mean {float(mean):.2f} out of 64, "
          f"probability of at most 16 violations {float(robust):.8f}, rounded loss 0.")
