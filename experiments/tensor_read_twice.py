"""Check the split read-twice 3-CNF reduction on a two-site, two-label tensor."""

from collections import Counter
from itertools import combinations

# Two labels at either site. In addition to same-site conflicts, different
# labels at opposite sites conflict. The four table entries have degree two.
conflicts = ((0, 1), (2, 3), (0, 3), (1, 2))
clauses = [[] for _ in range(12)]
incidences = [[] for _ in range(4)]
for i, (u, v) in enumerate(conflicts):
    incidences[u].append(i)
    incidences[v].append(i)

# Specialize the equality-wire complement to -1. Variables 'm' carry
# private complements s*w_u since p_u=-s*w_u, r=2 and D=deg u.
for vertex, (left, right) in enumerate(incidences):
    clauses[3 * vertex] = [('e', left), ('a', vertex), ('m', vertex)]
    clauses[3 * vertex + 1] = [('a', vertex), ('b', vertex), ('i', vertex)]
    clauses[3 * vertex + 2] = [('e', right), ('b', vertex)]

occurrences = Counter(var for clause in clauses for var in clause)
assert max(occurrences.values()) == 2
assert max(map(len, clauses)) == 3

# Expand 1 minus each product of complemented inputs, reducing repeated
# variables by idempotence before specializing. Keep the w monomial as
# its exact set of variables. A shared original edge has complement t.
terms = Counter()
for size in range(len(clauses) + 1):
    for selected in combinations(clauses, size):
        inputs = {var for clause in selected for var in clause}
        markers = tuple(sorted(i for kind, i in inputs if kind == 'm'))
        t_degree = sum(kind == 'e' for kind, _ in inputs)
        minus_ones = sum(kind in ('a', 'b', 'i') for kind, _ in inputs)
        terms[(markers, t_degree)] += (-1) ** (size + minus_ones)

projected = {markers: c for (markers, deg), c in terms.items()
             if len(markers) == 2 and deg == 4 and c}
expected = {(0, 2): 16, (1, 3): 16}  # (1-a)^4=16
assert projected == expected, projected

# Test the connector identity over GF(4), using alpha^2=alpha+1.
def multiply(a, b):
    value = (a if b & 1 else 0) ^ (a << 1 if b & 2 else 0)
    return value ^ 7 if value & 4 else value


a = 2
inverse = 3
assert multiply(a, inverse) == 1
matrix = ((1, a), (a, a))
contraction = [[multiply(matrix[i][0], matrix[0][j])
                ^ multiply(inverse, multiply(matrix[i][1], matrix[1][j]))
                for j in range(2)] for i in range(2)]
assert contraction == [[1 ^ a, 0], [0, multiply(1 ^ a, a)]]
print("4096 clause subsets checked. Projected numerator:", projected)
print("GF(4) connector:", contraction)
