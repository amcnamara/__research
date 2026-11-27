"""Exact square margins, perceptron recovery and completion of one sign layer."""

from itertools import combinations, product
from random import Random

from three_hole_augmentations import two_sat


def product_table(a, b, c):
    n = len(a)
    return [[a[i]*b[j]*c[(i+j) % n] for j in range(n)] for i in range(n)]


def square_fields(table):
    n = len(table)
    half = pow(2, -1, n)
    result = []
    for x in range(n):
        row = []
        for anchor in range(n):
            step = (anchor-x)*half % n
            row.append(sum(table[z][(x-z) % n] * table[(z+step) % n][(x-z) % n]
                           * table[z][(x-z+step) % n] * table[(z+step) % n][(x-z+step) % n]
                           for z in range(n)))
        result.append(row)
    return result


def line_margins(table, ideal, c, features):
    n = len(table)
    by_line = [sum(table[i][(x-i) % n] != ideal[i][(x-i) % n] for i in range(n))
               for x in range(n)]
    errors = sum(by_line)
    for x, row in enumerate(features):
        margin = c[x] * sum(m*v for m, v in zip(row, c))
        assert margin >= n*n - 2*(n * by_line[x] + 3*errors)
    return by_line


def read_perceptron(features, *, target=None, forced=()):
    h = [0]*len(features)
    labels, mistakes = [], []
    for x, row in enumerate(features):
        prediction = 1 if sum(w*v for w, v in zip(h, row)) >= 0 else -1
        mistaken = (prediction != target[x]) if target is not None else x in forced
        label = -prediction if mistaken else prediction
        labels.append(label)
        if mistaken:
            mistakes.append(x)
            h = [w+label*v for w, v in zip(h, row)]
    return labels, mistakes


def complete(layer, corners):
    n = len(layer)
    clauses = []
    for i, j in product(range(n), repeat=2):
        f, g, h = corners[i][j]
        if layer[(i+j) % n] == h:
            # Positive propositional literal means the corresponding spin equals +1.
            clauses.append((-f*(i+1), -g*(n+j+1)))
    solution = two_sat(2*n, clauses)
    if solution is None:
        return None
    a = [1 if i+1 in solution else -1 for i in range(n)]
    b = [1 if n+i+1 in solution else -1 for i in range(n)]
    assert all((a[i], b[j], layer[(i+j) % n]) != corners[i][j]
               for i, j in product(range(n), repeat=2))
    return a, b


def exact_recovery():
    n = 29
    rng = Random(21083)
    a, b, c = ([rng.choice((-1, 1)) for _ in range(n)] for _ in range(3))
    c[0] = -1
    ideal = product_table(a, b, c)
    received = [[-s if i == 1 or j == 2 else s for j, s in enumerate(row)]
                for i, row in enumerate(ideal)]
    corners = []
    for i in range(n):
        row = []
        for j in range(n):
            actual = a[i], b[j], c[(i+j) % n]
            choices = [f for f in product((-1, 1), repeat=3)
                       if f != actual and -f[0]*f[1]*f[2] == received[i][j]]
            row.append(rng.choice(choices))
        corners.append(row)
    features = square_fields(received)
    by_line = line_margins(received, ideal, c, features)
    margin_numerator = n*n - 2*(n*max(by_line) + 3*sum(by_line))
    assert margin_numerator > 0
    labels, mistakes = read_perceptron(features, target=c)
    assert labels == c and 0 < len(mistakes) <= n**4 // margin_numerator**2
    found = False
    for k in range(len(mistakes)+1):
        for indices in combinations(range(n), k):
            labels, _ = read_perceptron(features, forced=indices)
            if labels == c:
                assert complete(labels, corners) is not None
                found = True
    assert found
    return sum(by_line), len(mistakes)


def exhaustive():
    n = 3
    words = list(product((-1, 1), repeat=n))
    a, b, c = words[1], words[3], words[5]
    target = product_table(a, b, c)
    cases = 0
    for received_flat in product((-1, 1), repeat=n*n):
        table = [received_flat[i*n:(i+1)*n] for i in range(n)]
        features = square_fields(table)
        by_line = line_margins(table, target, c, features)
        errors = sum(by_line)
        # Inspect all anchors and all individual square bases, with their correct signs.
        best_changes = n
        for anchor, z in product(range(n), repeat=2):
            proposed = []
            for x in range(n):
                step = (anchor-x)*2 % n
                j = (x-z) % n
                proposed.append(c[anchor]*table[z][j]*table[(z+step) % n][j]
                                *table[z][(j+step) % n]*table[(z+step) % n][(j+step) % n])
            changed = [x for x in range(n) if proposed[x] != c[x]]
            refined = product_table(a, b, proposed)
            new_errors = sum(table[i][j] != refined[i][j] for i, j in product(range(n), repeat=2))
            assert new_errors == errors + sum(n-2*by_line[x] for x in changed)
            best_changes = min(best_changes, len(changed))
            if len(changed)*n <= 4*errors:
                # Exact optimization on the dense remaining pair table by enumerating the b layer.
                correlation = max(sum(abs(sum(table[i][j]*proposed[(i+j) % n]*v[j]
                                              for j in range(n))) for i in range(n))
                                  for v in words)
                assert n*n - correlation <= 10*errors
        assert best_changes*n <= 4*errors
        cases += 1
    return cases


if __name__ == '__main__':
    print('Exhaustive order-three received tables:', exhaustive())
    print('Order-29 errors on a full row and column, perceptron mistakes:', exact_recovery())
