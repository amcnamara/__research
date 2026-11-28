"""Optimize exact variable-length sign reads with rational arithmetic."""

from fractions import Fraction
from math import comb, prod


def count_lp(n, p):
    """Primal simplex for the count-mixture LP, starting with the all-read basis."""
    u = 1 - 2 * p
    goal = [comb(n, j) * p ** j * (1 - p) ** (n - j) / (1 + (-1) ** j * u ** n)
            for j in range(n + 1)]
    columns = [(ell, h) for ell in range(n, -1, -1) for h in range(n - ell + 1)]
    rows = []
    for j, target in enumerate(goal):
        row = [Fraction(comb(ell, j - h), 2 ** ell) if h <= j <= h + ell else Fraction(0)
               for ell, h in columns]
        rows.append(row + [target])
    basis = [columns.index((0, j)) for j in range(n + 1)]
    gain = [Fraction(ell) for ell, _ in columns]
    value = Fraction(0)
    pivots = 0
    while any(x > 0 for x in gain):
        entering = next(j for j, x in enumerate(gain) if x > 0)
        _, _, i = min((row[-1] / row[entering], basis[i], i)
                      for i, row in enumerate(rows) if row[entering] > 0)
        pivot = [x / rows[i][entering] for x in rows[i]]
        for r, row in enumerate(rows):
            if r != i and row[entering]:
                scale = row[entering]
                rows[r] = [x - scale * y for x, y in zip(row, pivot)]
        rows[i] = pivot
        basis[i] = entering
        profit = gain[entering]
        value += profit * pivot[-1]
        gain = [x - profit * y for x, y in zip(gain, pivot)]
        pivots += 1
    assert min(row[-1] for row in rows) >= 0
    primal = {columns[j]: row[-1] for j, row in zip(basis, rows) if row[-1]}
    for j in range(n + 1):
        actual = sum(w * Fraction(comb(ell, j - h), 2 ** ell) for (ell, h), w in primal.items()
                     if h <= j <= h + ell)
        assert actual == goal[j]
    assert value == sum(ell * w for (ell, h), w in primal.items())
    assert value == 2 * sum(j * w for j, w in enumerate(goal))
    assert n - value == n * (u - u ** (2 * n - 1)) / (1 - u ** (2 * n))
    return pivots


def flag_weights(ps):
    us = [1 - 2 * p for p in ps]
    d = prod(us)
    weights = {}
    for mask in range(1, 1 << len(ps)):
        base = prod(2 * p if mask & (1 << i) else us[i] for i, p in enumerate(ps))
        correction = 1 - prod(-u for i, u in enumerate(us) if mask & (1 << i))
        weights[mask] = base * correction / (1 - d ** 2)
    assert sum(weights.values()) == 1 and min(weights.values()) > 0
    for i, u in enumerate(us):
        assert sum(w for mask, w in weights.items() if not mask & (1 << i)) == (u - d ** 2 / u) / (1 - d ** 2)
    return weights


def all_signings(ps):
    n = len(ps)
    size = 1 << n
    law = flag_weights(ps)
    d = prod(1 - 2 * p for p in ps)
    unconstrained = [prod(p if error & (1 << i) else 1 - p for i, p in enumerate(ps))
                     for error in range(size)]
    even = [word for word in range(size) if word.bit_count() % 2 == 0]
    for hidden in range(size):
        result = dict.fromkeys(even, Fraction(0))
        for mask, w in law.items():
            given = hidden & ~mask
            share = w / (1 << (mask.bit_count() - 1))
            for word in even:
                if word & ~mask == given:
                    result[word] += share
        z = (1 + (-1) ** hidden.bit_count() * d) / 2
        assert sum(result.values()) == 1
        assert all(result[word] == unconstrained[hidden ^ word] / z for word in even)
    return size * len(even)


def adaptive_traces(n):
    tested = 0
    for strategy in range(6):
        by_leaf = {}
        for hidden in range(1 << n):
            remaining = list(range(n))
            answers = []
            total = 0
            while remaining:
                if strategy != 0 and (total + 3 * len(answers) + strategy) % 5 == 0:
                    break
                i = remaining.pop((strategy + total + len(answers)) % len(remaining))
                bit = (hidden >> i) & 1
                answers.append((i, bit))
                total += bit
            predicted = sum(1 << j for j in range(n) if (j + total + len(answers)) % 3 == 0)
            if predicted.bit_count() % 2:
                predicted ^= 1
            error = predicted ^ hidden
            read_errors = sum((error >> i) & 1 for i, _ in answers)
            delta = 2 * (error.bit_count() - read_errors) - len(remaining)
            leaf = tuple(answers)
            by_leaf[leaf] = by_leaf.get(leaf, 0) + delta
            tested += 1
        assert all(v == 0 for v in by_leaf.values())
    return tested


if __name__ == "__main__":
    odds = (Fraction(1, 8), Fraction(1, 4), Fraction(2, 5))
    pivots = sum(count_lp(n, p) for n in range(3, 11) for p in odds)
    print(f"Solved 24 rational count linear programs independently in {pivots} simplex pivots.")
    atoms = 0
    for n in range(3, 7):
        for ps in ([p] * n for p in odds):
            atoms += all_signings(ps)
        atoms += all_signings([odds[i % 3] for i in range(n)])
    print(f"Verified {atoms:,} exact difference-word probabilities over all signings at uniform and unequal odds.")
    traces = sum(adaptive_traces(n) for n in range(3, 9))
    print(f"Checked the conditional unread-error identity on {traces:,} variable-stopping input traces.")
