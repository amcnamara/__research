"""Exact compression of a classical selector law from its first three moments."""

from fractions import Fraction as F
from itertools import product
from math import sqrt


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def matvec(a, x):
    return [dot(row, x) for row in a]


def transpose(a):
    return list(zip(*a))


def matmul(a, b):
    return [[dot(row, col) for col in transpose(b)] for row in a]


def inverse(a):
    n = len(a)
    rows = [[F(x) for x in row] + [F(i == j) for j in range(n)]
            for i, row in enumerate(a)]
    for i in range(n):
        j = next(j for j in range(i, n) if rows[j][i])
        rows[i], rows[j] = rows[j], rows[i]
        scale = rows[i][i]
        rows[i] = [x / scale for x in rows[i]]
        for j in range(n):
            if j != i and rows[j][i]:
                scale = rows[j][i]
                rows[j] = [x - scale*y for x, y in zip(rows[j], rows[i])]
    return [row[n:] for row in rows]


def moment_matrices(law):
    n = len(next(iter(law)))
    features = {word: [1, *word] for word in law}

    def gram_entry(i, j, pin=None):
        return sum(mass * features[word][i] * features[word][j]
                   for word, mass in law.items() if pin is None or word[pin])

    g = [[gram_entry(i, j) for j in range(n+1)] for i in range(n+1)]
    g_inv = inverse(g)
    kernels = []
    for k in range(n):
        h = [[gram_entry(i, j, k) for j in range(n+1)] for i in range(n+1)]
        one = matmul(g_inv, h)
        zero = [[int(i == j)-v for j, v in enumerate(row)] for i, row in enumerate(one)]
        kernels.append([zero, one])
    return g, g_inv, kernels


def code_law(r, shift=0):
    n = 2**r - 1
    return {tuple(((s & v).bit_count() + (shift >> (v-1))) % 2
                  for v in range(1, n+1)): F(1, n+1) for s in range(n+1)}


def prefix_process(law, threshold=0):
    g, g_inv, kernels = moment_matrices(law)
    n = len(kernels)
    paths = {(): [F(1)] + [F(0)]*n}
    mass = F(1)
    leakage = []
    for choices in kernels:
        next_paths = {}
        next_mass = 0
        for prefix, vec in paths.items():
            for bit, k in enumerate(choices):
                v = matvec(k, vec)
                prob = dot(v, matvec(g, v))
                if prob and prob >= threshold:
                    next_paths[(*prefix, bit)] = v
                    next_mass += prob
        assert 0 <= next_mass <= mass
        leakage.append(mass-next_mass)
        mass = next_mass
        paths = next_paths
    weights = {z: dot(v, matvec(g, v)) for z, v in paths.items()}
    return weights, leakage, g_inv


def exact_flat():
    outcomes = 0
    for r in (2, 3):
        n = 2**r - 1
        same = None
        for shift in (0, 1, 3):
            law = code_law(r, shift)
            g, _, ks = moment_matrices(law)
            if same is not None:
                assert g == same
            same = g
            for choices in ks:
                for k in choices:
                    assert matmul(k, k) == k
            pred, loss, _ = prefix_process(law)
            assert pred == law and sum(loss) == 0
            assert (tuple([0]*n) in law) == (shift == 0 or
                   any(all(((s & v).bit_count() & 1) == ((shift >> (v-1)) & 1)
                           for v in range(1, n+1)) for s in range(n+1)))
            outcomes += len(law)
    return outcomes


def contaminated():
    # Three source blocks have one sensitive selection apiece. The successful
    # choice must contain literal 3 in the row forbidding endpoint 001.
    n = 3
    old = code_law(2)
    trials = 0
    for k in (12, 14, 20):
        noise = F(1, 2**k)
        law = {w: (1-noise)*old.get(w, 0) + noise/F(2**n)
               for w in product((0, 1), repeat=n)}
        good = (0,)*n
        pred, ell, g_inv = prefix_process(law)
        delta = sum(sqrt(loss) for loss in ell)
        assert 0 < delta < sqrt(law[good])/4
        leverage = {}
        for w, p in law.items():
            phi = [1, *w]
            leverage[w] = p * dot(phi, matvec(g_inv, phi))
        assert sum(leverage.values()) == n+1
        tail = sum(law[w]*(1-h) for w, h in leverage.items())
        assert float(tail) <= delta**2 + 1e-12
        retained, _, _ = prefix_process(law, law[good]/(8*(n+1)))
        assert good in retained and retained[good] == pred[good]
        assert pred[good] > law[good]/(6*(n+1))
        trials += 1
    return trials


def pin_checks():
    words = tuple(product((0, 1), repeat=3))
    checks = 0
    # A corner exclusion is true if some selected coordinate differs.
    for choice in (0, 1):
        clauses = []
        for bad in words[1:]:
            if bad == (0, 0, 1):
                scope = (0, 2) if choice == 0 else (0, 1)
            else:
                true_site = bad.index(1)
                scope = (true_site, (true_site + 1) % 3)
            clauses.append((bad, scope))
        for w in words:
            ok = all(any(w[j] != bad[j] for j in scope) for bad, scope in clauses)
            assert ok == (w == (0, 0, 0) and choice == 0)
            checks += 1
    return checks


if __name__ == '__main__':
    print('Exact support atoms recovered from low-order tables:', exact_flat())
    print('Nonflat laws passing the leakage criterion and prefix search:', contaminated())
    print('Proper native pin and selector cases:', pin_checks())
