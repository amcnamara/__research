"""Exact controls for the physical product certificate and its deterministic decoder."""
from fractions import Fraction
from itertools import combinations, product
from math import log2

from thermal_parity_at_exact_interaction_order import labels, loss

def conflict_edges(vertices):
    edges = []
    for i, j in combinations(range(len(vertices)), 2):
        c, mask, word = vertices[i]
        d, other_mask, other = vertices[j]
        if c == d or mask & other_mask & (word ^ other):
            edges.append((i, j))
    return edges

def score(values, edges):
    return sum(values) - sum(values[i]*values[j] for i, j in edges)

def decode(values, edges, vertices):
    values = list(values)
    initial = score(values, edges)
    for i in range(len(values)):
        neighbors = [v if u == i else u for u, v in edges if i in (u, v)]
        values[i] = int(sum(values[j] for j in neighbors) <= 1)
    rounded = score(values, edges)
    assert rounded >= initial
    for u, v in edges:
        if values[u] and values[v]:
            values[v] = 0
    partial = 0
    for v, present in enumerate(values):
        if present:
            partial |= vertices[v][2]
    return partial, sum(values)

def controls():
    rows = [(1, 2, 3), (-1, 3, 4)]
    vertices = labels(rows)
    edges = conflict_edges(vertices)
    scores = []
    for word in product((0, 1), repeat=len(vertices)):
        current = score(word, edges)
        scores.append(current)
        # Deletion directly on this chosen conflict set.
        independent = list(word)
        for u, v in edges:
            if independent[u] and independent[v]:
                independent[v] = 0
        filled = 0
        for i, selected in enumerate(independent):
            if selected:
                filled |= vertices[i][2]
        assert len(rows)-loss(filled, rows) >= sum(independent) >= current
    assert Fraction(sum(scores), len(scores)) == 3*len(rows)-Fraction(len(edges), 4)
    checked = 0
    for original in range(16):
        if loss(original, rows):
            continue
        for noise in [Fraction(1, 4096), Fraction(1, 1024)]:
            biases = [1-noise if original & mask == word else noise
                      for _, mask, word in vertices]
            for orientation in (0, 1):
                absolute = [1-p if orientation else p for p in biases]
                choices = [absolute, [1-p for p in absolute]]
                best = max(choices, key=lambda ps: score(ps, edges))
                assert score(best, edges) > Fraction(7, 8)*len(rows)
                answer, size = decode(best, edges, vertices)
                assert size == len(rows) and loss(answer, rows) == 0
                checked += 1
    # Check the restricted base masses by real summation on a smaller graph,
    # with both possible absolute reference orientations included.
    h, j, q = 160, 200, 118
    m = len(rows)
    wins = []
    for word, lp in zip(product((0, 1), repeat=len(vertices)), scores):
        size = sum(word)
        e = size - lp
        negative_score = score([1-y for y in word], edges)
        bad = max(lp, negative_score) <= Fraction(3*m, 4)
        wins.append((bad, h*size-j*e, q*m+(h-j)*size-j*e))
    for active in (0, 1):
        index = 1 if active else 2
        cap = 120*m if active else q*m + 1
        assert sum(Fraction(2)**(case[index]-cap-6*m) for case in wins if case[0]) <= 1
    # Completeness on a product conditional reward gate. Its entropy minus
    # its expected unit penalty equals the exact one-bit log partition.
    for penalty in (0, 1):
        prob = 1/(1+2**penalty)
        entropy = -prob*log2(prob)-(1-prob)*log2(1-prob)
        assert abs(entropy-penalty*prob-log2(1+2**(-penalty))) < 1e-14
    return checked

if __name__ == '__main__':
    print('4096 raw conflict sets checked;', controls(), 'biased product trials decoded.')
