"""Weighted evaluation spans on ordered, independently double-guarded flags.

A guard is (linear mask, offset) with required value one when active.
Index 0 comes first. No implicit grouping or naming beyond the given order.
"""

from readout_frontier import guard, basis_insert, moments


def indices(mask):
    while mask:
        p = mask & -mask
        yield p.bit_length() - 1
        mask ^= p


def profile(rows):
    """Weights of the actual multilinear activations and double depths."""
    n = len(rows)
    weights = [1] * n
    heights = [0] * n
    for i in reversed(range(n)):
        tests = rows[i]
        assert len(tests) <= 2
        if len(tests) == 2:
            assert tests[0][0] != tests[1][0] and all(a for a, _ in tests)
        activation = {0}
        for mask, c in tests:
            assert 0 <= mask < 1 << n and not (mask % (2 << i)) and c in (0, 1)
            aff = [1 << j for j in indices(mask)] + [0] * c
            terms = set()
            for a in activation:
                for b in aff:
                    terms.symmetric_difference_update([a | b])
            activation = terms
        weights[i] = max([1] + [sum(weights[j] for j in indices(term)) for term in activation])
        heights[i] = (len(tests) == 2) + max(
            (heights[j] for m, _ in tests for j in indices(m)), default=0)
        assert weights[i] <= 1 << heights[i]
    return tuple(weights), tuple(heights)


def masks(weights, budget):
    current = [(0, 0)]
    for j, w in enumerate(weights):
        current += [(x | (1 << j), cost+w) for x, cost in current if cost+w <= budget]
    return [x for x, _ in current]


def legal(word, rows):
    return word < 1 << len(rows) and all(
        all(guard(word, a) for a in rows[i]) for i in indices(word))


def span(rows, budget):
    columns = masks(profile(rows)[0], budget)
    samples = [0]
    for i in reversed(range(len(rows))):
        extensions = samples + [x | (1 << i) for x in samples
                                if all(guard(x, a) for a in rows[i])]
        basis = {}
        samples = [x for x in extensions if basis_insert(basis, moments(x, columns))]
    return columns, samples


def solve(rows, target):
    w, _ = profile(rows)
    budget = max((w[i] for i in indices(target[0])), default=0)
    for x in span(rows, budget)[1]:
        if guard(x, target):
            assert legal(x, rows)
            return x
    return None


def stack(rows, tests):
    """Put a balanced binary AND above the old flags and affine tests."""
    tests = list(tests)
    assert len(tests) >= 2
    layers = []
    while len(tests) > 1:
        size = len(tests) // 2
        shifted = [(m << size, c) for m, c in tests]
        layers.append(size)
        rows = [shifted[2*j:2*j+2] for j in range(size)] + [
            [(m << size, c) for m, c in g] for g in rows]
        tests = [(1 << j, 0) for j in range(size)] + shifted[2*size:]
    assert tests == [(1, 0)]
    return rows, sum(layers)


def coloring(n, edges, double_only=False):
    """R6 occurrence flags with one readout. Optionally pad every old guard."""
    bad = [(3*i+a, 3*i+b) for i in range(n) for a in range(3) for b in range(a+1, 3)]
    bad += [(3*i+c, 3*j+c) for i, j in edges for c in range(3)]
    copies = [i for pair in bad for i in pair]
    positions = [[] for _ in range(3*n)]
    for j, i in enumerate(copies):
        positions[i].append(j)
    tests = [((1 << a) | (1 << b), 1)
             for series in positions for a, b in zip(series, series[1:])]
    tests += [(sum(1 << positions[3*i+c][0] for c in range(3)), 0) for i in range(n)]
    rows = [[] for _ in range(len(copies) + double_only * len(bad))]
    for i in range(len(bad)):
        rows[2*i].append((1 << (2*i+1), 1))
        if double_only:
            rows[2*i].append((1 << (len(copies)+i), 0))
    result, added = stack(rows, tests)
    return result, [None]*added + copies + [None]*(double_only*len(bad)), bad
