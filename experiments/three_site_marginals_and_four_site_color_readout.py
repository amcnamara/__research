"""Exact controls for ternary coloring encoded by pairs of Boolean signs."""
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from random import Random

COLORS = range(3)


def proper_assignments(n, edges):
    return [c for c in product(COLORS, repeat=n) if all(c[i] != c[j] for i, j in edges)]


def make_formula(n, edges):
    # A literal is (site index, sign-flip bit).
    rows = [tuple((4*v+j, 0) for j in tri)
            for v in range(n) for tri in combinations(range(4), 3)]
    helpers = []
    for u, v in edges:
        for t, neg in product(COLORS, range(2)):
            z = 4*n+len(helpers)
            helpers.append((u, v, t, neg))
            rows.extend((((4*u, 0), (4*u+t+1, 0), (z, 0)),
                         ((4*v, 0), (4*v+t+1, 0), (z, neg))))
    return rows, helpers


def loss(word, rows):
    return sum(len({((word >> i) & 1) ^ neg for i, neg in row}) == 1 for row in rows)


def word_atoms(n, edges):
    rows, helpers = make_formula(n, edges)
    out = []
    for colors in proper_assignments(n, edges):
        for phases in product(range(2), repeat=n):
            data = sum((phases[v] ^ int(j != 0 and j != colors[v]+1)) << (4*v+j)
                       for v in range(n) for j in range(4))
            free = []
            for i, (u, v, t, neg) in enumerate(helpers, 4*n):
                if colors[u] == t:
                    data |= (1 ^ phases[u]) << i
                elif colors[v] == t:
                    data |= (1 ^ phases[v] ^ neg) << i
                else:
                    free.append(i)
            for bits in product(range(2), repeat=len(free)):
                word = data | sum(b << i for b, i in zip(bits, free))
                assert loss(word, rows) == 0
                out.append(word)
    assert len(out) == len(set(out)) == len(proper_assignments(n, edges)) * 2**n * 4**len(edges)
    return out


def gram_thirds(n, helpers):
    # Each coordinate has squared norm 1/3, including a private helper residual.
    vectors = []
    for v, j in product(range(n), range(4)):
        vectors.append({(v, c): 1 if j in (0, c+1) else -1 for c in COLORS})
    for i, (u, v, t, neg) in enumerate(helpers):
        vectors.append({(u, t): -1, (v, t): 2*neg-1, ('z', i): 1})
    return [[sum(a*b.get(k, 0) for k, a in d.items()) for b in vectors] for d in vectors]


def test_tables(n, edges, have_words):
    rows, helpers = make_formula(n, edges)
    gram = gram_thirds(n, helpers)
    total_sites = len(gram)
    assert all(gram[i][i] == 3 for i in range(total_sites))
    assert all(abs(gram[i][j]) <= 2 for i, j in combinations(range(total_sites), 2))
    for row in rows:
        for (i, a), (j, b) in combinations(row, 2):
            assert (-1)**(a ^ b)*gram[i][j] == -1
    if have_words:
        words = word_atoms(n, edges)
        masks = [sum(((w >> i) & 1) << j for j, w in enumerate(words))
                 for i in range(total_sites)]
        full = (1 << len(words))-1
    checked = 0
    for i, j, k in combinations(range(total_sites), 3):
        for a, b, c in product((-1, 1), repeat=3):
            num = 3+a*b*gram[i][j]+a*c*gram[i][k]+b*c*gram[j][k]
            assert 0 <= num <= 24
            if have_words:
                selected = full
                for spin, idx in ((a, i), (b, j), (c, k)):
                    selected &= masks[idx] if spin == -1 else full ^ masks[idx]
                assert 24*selected.bit_count() == num*len(words)
            checked += 1
    if have_words:
        for u, v in combinations(range(n), 2):
            for t in COLORS:
                parity = masks[4*u] ^ masks[4*u+t+1] ^ masks[4*v] ^ masks[4*v+t+1]
                avg = 1-2*Q(parity.bit_count(), len(words))
                colors = proper_assignments(n, edges)
                actual = Q(sum(c[u] == c[v] for c in colors), len(colors))
                assert (1+3*avg)/4 == actual
    return checked


def single_edge_loss():
    rows, helpers = make_formula(2, [(0, 1)])
    perfect = set(word_atoms(2, [(0, 1)]))
    for w in range(1 << (8+len(helpers))):
        vloss = loss(w, rows)
        assert (w in perfect) == (vloss == 0)
        colors = []
        for v in range(2):
            ports = [((w >> (4*v+j)) & 1) for j in range(4)]
            colors.append(ports[1:].index(ports[0]) if sum(ports) == 2 else 0)
        assert int(colors[0] == colors[1]) <= vloss
    return len(perfect)


def triangle_kernel_colors(n, edges):
    edge_set = {tuple(sorted(e)) for e in edges}
    tri = [t for t in combinations(range(n), 3) if all(p in edge_set for p in combinations(t, 2))]
    matrix = [[Q(i in t) for i in range(n)] for t in tri]
    pivots = []
    for j in range(n):
        i = len(pivots)
        row = next((k for k in range(i, len(matrix)) if matrix[k][j]), None)
        if row is None:
            continue
        matrix[i], matrix[row] = matrix[row], matrix[i]
        matrix[i] = [x/matrix[i][j] for x in matrix[i]]
        for k, r in enumerate(matrix):
            if k != i and r[j]:
                matrix[k] = [x-r[j]*y for x, y in zip(r, matrix[i])]
        pivots.append(j)
    free = sorted(set(range(n))-set(pivots))
    classes = []
    for values in product((-1, 2), repeat=len(free)):
        x = dict(zip(free, values))
        for j, row in zip(pivots, matrix):
            x[j] = -sum(row[i]*x[i] for i in free)
        if set(x.values()) <= {-1, 2}:
            classes.append({i for i, v in x.items() if v == 2})
    words = []
    for a, b in product(classes, repeat=2):
        if a & b:
            continue
        c = tuple(0 if i in a else 1 if i in b else 2 for i in range(n))
        if all(c[u] != c[v] for u, v in edges):
            words.append(c)
    return len(free), set(words)


def check_frontend():
    rainbow = list(permutations(COLORS))
    for literals in product(range(2), repeat=3):
        min_bad = min(sum(a == b for a,b in zip(color, literals)) for color in rainbow)
        assert min_bad == int(len(set(literals)) == 1)
    for a, b in product(COLORS, repeat=2):
        min_bad = min(int(c == d)+sum(x == y for x in (a,b) for y in (c,d))
                      for c,d in product(COLORS, repeat=2))
        assert min_bad == int(a != b)
    rng = Random(8416)
    for n in (4, 5, 6, 7):
        for _ in range(11):
            edges = [p for p in combinations(range(n), 2) if rng.randrange(3)]
            dim, decoded = triangle_kernel_colors(n, edges)
            assert decoded == set(proper_assignments(n, edges))
    n = 60
    edges = [(i, j) for i in range(n) for j in (i+1, i+2) if j < n]
    dim, decoded = triangle_kernel_colors(n, edges)
    assert dim == 2 and len(decoded) == 6


if __name__ == '__main__':
    edge_count = single_edge_loss()
    triangle = [(0, 1), (1, 2), (0, 2)]
    tables = sum(test_tables(3, es, True) for es in (triangle, triangle[:2]))
    no_graph = list(combinations(range(4), 2))
    assert not proper_assignments(4, no_graph)
    local_no = test_tables(4, no_graph, False)
    check_frontend()
    print(f'{1 << 14} edge-gadget loss checks, {edge_count} perfect words')
    print(f'{tables} exact YES triple atoms, {local_no} consistent NO triple atoms')
    print('four-site readout matches every color overlap on the path and triangle; '
          '60-site triangle-kernel decoder recovers six words')
