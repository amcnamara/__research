"""From arbitrary short SAT to a supplied coloring with exactly one failed edge."""
from itertools import permutations, product
from random import Random
from shutil import which
from subprocess import run


def near_graph(cnf, n):
    # The first three vertices are the named palette T,F,B, in that order.
    colors = [0, 1, 2]
    edges = [(0, 1), (0, 2), (1, 2)]

    def vertex(color):
        colors.append(color)
        return len(colors) - 1

    def bit(value):
        v, w = vertex(int(not value)), vertex(int(value))
        edges.extend([(v, w), (v, 2), (w, 2)])
        return v, w

    def triangle(lits):
        palette = next(p for p in permutations(range(3))
                       if all(c != colors[l] for c, l in zip(p, lits)))
        u, v, w = [vertex(c) for c in palette]
        edges.extend([(u, v), (v, w), (u, w)] + list(zip((u, v, w), lits)))

    raw = [bit(False) for _ in range(n)]
    guard = bit(True)
    clauses = []
    for clause in cnf:
        lits = [raw[i][int(not val)] for i, val in clause]
        if len(lits) == 3:
            h = bit(False)
            clauses.extend([(guard[0], lits[0], h[0]), (h[1], *lits[1:])])
        else:
            row = [guard[0]] + lits
            clauses.append(tuple(row + [row[-1]] * (3-len(row))))
    for a, b, c in clauses:
        sv = next(v for v in (True, False)
                  if len({colors[a], colors[b], int(not v)}) > 1 and
                  len({int(v), colors[c], 1}) > 1)
        s, neg = bit(sv)
        triangle((a, b, s))
        triangle((neg, c, 1))
    edges.append((guard[0], 0))
    edges = list(set(tuple(sorted(e)) for e in edges))
    assert sum(colors[a] == colors[b] for a, b in edges) == 1
    return colors, edges


def solver_colors(count, edges):
    clauses = []
    def v(i, c):
        return 3*i+c+1
    for i in range(count):
        clauses.append([v(i, c) for c in range(3)])
        for a, b in ((0, 1), (0, 2), (1, 2)):
            clauses.append([-v(i, a), -v(i, b)])
    for i, j in edges:
        for c in range(3):
            clauses.append([-v(i, c), -v(j, c)])
    text = 'p cnf %d %d\n' % (3*count, len(clauses))
    text += ''.join(' '.join(map(str, c)) + ' 0\n' for c in clauses)
    out = run(['z3', '-dimacs', '-in'], input=text, text=True, capture_output=True, check=True)
    return 's SATISFIABLE' in out.stdout


def test():
    rng = Random(331171)
    results = [0, 0]
    checks = 0
    for _ in range(65):
        cnf = [tuple((i, rng.randrange(2)) for i in rng.sample(range(4), rng.randrange(4)))
               for _ in range(rng.randrange(1, 9))]
        colors, edges = near_graph(cnf, 4)
        expected = any(all(any(w[i] == b for i, b in c) for c in cnf) for w in product(range(2), repeat=4))
        if which('z3'):
            assert solver_colors(len(colors), edges) == expected
            checks += 1
        results[expected] += 1
    return results, checks


if __name__ == '__main__':
    print('guarded SAT-to-near-colorings (negative, positive), Z3 confirmations', test())
