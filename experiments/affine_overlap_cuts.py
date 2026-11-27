"""Check exact counting and witness extraction from shared linear observations."""

from itertools import combinations
from random import Random

from semantic_walsh_rank import parity, solve_equations


def basis(vectors):
    pivots = {}
    for row in vectors:
        while row and row.bit_length() in pivots:
            row ^= pivots[row.bit_length()]
        if row:
            pivots[row.bit_length()] = row
    return tuple(pivots.values())


def intersection(left, right):
    # Record the left part of each eliminated vector.
    pivots = {}
    common = []
    for side, vectors in enumerate((left, right)):
        for row in vectors:
            tag = row if side == 0 else 0
            while row and row.bit_length() in pivots:
                other, left_part = pivots[row.bit_length()]
                row ^= other
                tag ^= left_part
            if row:
                pivots[row.bit_length()] = row, tag
            elif tag:
                common.append(tag)
    return basis(common)


def evaluate(forms, word):
    return tuple(parity(form & word) for form in forms)


def solve_tree(n, tables):
    """Count assignments to n bits and retain one word, using an interval tree."""
    all_forms = [forms for forms, allowed in tables]
    width = 0

    def visit(lo, hi):
        nonlocal width
        inside = basis(row for forms in all_forms[lo:hi] for row in forms)
        outside = basis(row for forms in all_forms[:lo] + all_forms[hi:] for row in forms)
        boundary = intersection(inside, outside)
        width = max(width, len(boundary))
        states = {}

        def add(word, count):
            key = evaluate(boundary, word)
            old_count = states.get(key, (0, word))[0]
            states[key] = old_count + count, word

        if hi - lo == 1:
            forms, allowed = tables[lo]
            for labels in allowed:
                solution = solve_equations(zip(forms, labels), n)
                if solution is not None:
                    add(solution[0], 1)
        else:
            mid = (lo + hi) // 2
            left, outcomes_l = visit(lo, mid)
            right, outcomes_r = visit(mid, hi)
            for count_l, witness_l in outcomes_l.values():
                for count_r, witness_r in outcomes_r.values():
                    labels = evaluate(left, witness_l) + evaluate(right, witness_r)
                    solution = solve_equations(zip(left + right, labels), n)
                    if solution is not None:
                        add(solution[0], count_l * count_r)
        return inside, states

    full, counts = visit(0, len(tables))
    count, witness = counts.get((), (0, 0))
    if count:
        assert all(evaluate(f, witness) in allowed for f, allowed in tables)
    return count << (n - len(full)), witness, width


def pinned_native(n, rows, pin):
    equations = [(sum(1 << v for v in row), 1) for row in rows]
    chart = solve_equations(equations + [(1, pin)], n)
    if chart is None:
        return 0, None
    origin, directions = chart
    tables = []
    for row in rows:
        forms = tuple(sum(((d >> v) & 1) << j for j, d in enumerate(directions)) for v in row)
        offset = tuple((origin >> v) & 1 for v in row)
        legal = {tuple(old ^ int(j == i) for i, old in enumerate(offset)) for j in range(3)}
        tables.append((forms, legal))
    count, latent, width = solve_tree(len(directions), tables)
    witness = origin
    for j, change in enumerate(directions):
        if latent & (1 << j):
            witness ^= change
    return count, witness if count else None


def native_controls():
    rng = Random(281)
    cases = feasible = 0
    for n in range(4, 10):
        triples = list(combinations(range(n), 3))
        for size in range(1, min(11, len(triples)) + 1):
            for repeat in range(3):
                rows = rng.sample(triples, size)
                for pin in (0, 1):
                    def passes(x):
                        return x % 2 == pin and all(sum(x >> i & 1 for i in row) == 1 for row in rows)
                    count, witness = pinned_native(n, rows, pin)
                    assert count == sum(passes(x) for x in range(1 << n))
                    if count:
                        assert passes(witness)
                        feasible += 1
                    cases += 1
    return cases, feasible


def or_controls():
    sizes = (3, 7, 15, 31)
    results = []
    for n in sizes:
        # Raw z_0,...,z_(n-1) and the n-1 interior carries, in that order.
        tables = []
        for i in range(n):
            left = 0 if i == 0 else 1 << (n + i - 1)
            x = 1 << i
            right = 0 if i == n - 1 else 1 << (n + i)
            legal = set()
            for a in range(2):
                for b in range(2):
                    c = a | b
                    if i == n - 1 and c == 0:
                        continue
                    legal.add((a, b, 0 if i == n - 1 else c))
            tables.append(((left, x, right), legal))
        count, witness, width = solve_tree(2*n - 1, tables)
        assert count == (1 << n) - 1 and width <= 2
        results.append((n, width, count))
    return results


def grid_controls():
    side = 3
    edges = []
    for i in range(side):
        for j in range(side):
            v = i*side + j
            if j + 1 < side:
                edges.append((v, v+1))
            if i + 1 < side:
                edges.append((v, v+side))
    edge_scopes = [(1 << u) | (1 << v) for u, v in edges]
    n = side*side
    m = len(edges)
    controls = 0
    smallest = n
    for mask in range(1 << m):
        if 3 * min(mask.bit_count(), m - mask.bit_count()) < m:
            continue
        parts = [0, 0]
        for j, scope in enumerate(edge_scopes):
            parts[mask >> j & 1] |= scope
        b = (parts[0] & parts[1]).bit_count()
        assert 6*b*b >= m
        smallest = min(smallest, b)
        controls += 1
    tables = [((1 << u, 1 << v), {(0, 0), (0, 1), (1, 0)}) for u, v in edges]
    count, _, _ = solve_tree(n, tables)
    assert count == sum(all(x & e != e for e in edge_scopes) for x in range(1 << n))
    assert all(all((1 << i) & e != e for e in edge_scopes) for i in range(n))
    return controls, smallest, count


if __name__ == '__main__':
    print('Native pinned comparisons and feasible words:', native_controls())
    print('OR inputs, measured widths and counts:', or_controls())
    print('Balanced grid cuts, smallest interface and grid count:', grid_controls())
