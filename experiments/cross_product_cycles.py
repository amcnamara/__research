"""Deterministic Schur pivots and end-to-end verification for binary cross-product blocks."""

from collections import Counter, deque
from itertools import product
from random import Random

from quadratic_pair_dichotomy import image, parity, rank, solve_columns
from quadratic_triple_planes import cross


ALT = tuple(tuple(cross(x, 1 << j) for j in range(3)) for x in range(8))
MATRICES = [tuple((mask >> (3*j)) & 7 for j in range(3)) for mask in range(512)]
ALTSHIFT = {a: x for x, a in enumerate(ALT)}


def transpose_image(columns, x):
    return sum(parity(x & a) << j for j, a in enumerate(columns))


def cycle_columns(edges, labels):
    """Row i receives its local alternating block and the edge from column i+1."""
    n = len(edges)
    return [(ALT[labels[i]][j] << (3*i)) ^ (edges[i-1][j] << (3*((i-1) % n)))
            for i in range(n) for j in range(3)]


def cycle_pivot(edges):
    n = len(edges)
    if n == 2:
        return next(v for v in product(range(8), repeat=2) if rank(cycle_columns(edges, v)) == 6)

    simple = next((i for i, a in enumerate(edges) if rank(a) == 1), None)
    if simple is not None:
        # Rotate the rank-one edge to position n-1.
        cut = (simple+1) % n
        es = edges[cut:] + edges[:cut]
        a = next(col for col in es[-1] if col)
        b = sum(bool(col) << j for j, col in enumerate(es[-1]))
        # The edge a b^T imposes independent endpoint requirements.
        v = [next(x for x in range(1, 8) if parity(b & x) and transpose_image(es[0], x))]
        for j in range(1, n-1):
            cov = transpose_image(es[j-1], v[-1])
            v.append(next(x for x in range(1, 8) if parity(cov & x) and transpose_image(es[j], x)))
        cov = transpose_image(es[-2], v[-1])
        v.append(next(x for x in range(1, 8) if parity(cov & x) and parity(a & x)))
        return v[-cut:] + v[:-cut] if cut else v

    v = [0] * n
    v[1] = next(x for x in range(1, 8) if image(edges[0], x) and transpose_image(edges[1], x))
    first = image(edges[0], v[1])
    for j in range(2, n-1):
        cov = transpose_image(edges[j-1], v[j-1])
        v[j] = next(x for x in range(1, 8) if parity(cov & x) and transpose_image(edges[j], x))
    cov = transpose_image(edges[-2], v[-2])
    v[-1] = next(x for x in range(1, 8)
                 if parity(cov & x) and transpose_image(edges[-1], x) not in (0, first))
    for v[0] in range(8):
        if rank(cycle_columns(edges, v)) == 3*n:
            return v
    raise AssertionError('quadratic coefficient disappeared')


def shortest_cycle(adj):
    """Edges point from each row to its off-diagonal dependencies."""
    best = []
    for start in range(len(adj)):
        paths = {start: (start,)}
        queue = deque([start])
        while queue:
            i = queue.popleft()
            for j in adj[i]:
                if j == start:
                    if not best or len(paths[i]) < len(best):
                        best = list(paths[i])
                    continue
                if j not in paths:
                    paths[j] = paths[i] + (j,)
                    queue.append(j)
    return best


def block(cols, row, site, half):
    j = 6*site + 3*half
    return tuple((a >> (3*row)) & 7 for a in cols[j:j+3])


def evaluate(cols, word):
    n = len(cols)//6
    return image(cols, word) ^ sum(cross((word >> (6*i)) & 7, (word >> (6*i+3)) & 7) << (3*i)
                                   for i in range(n))


def extract(word, sites):
    return sum(((word >> (3*site)) & 7) << (3*j) for j, site in enumerate(sites))


def solve(cols, target, measures):
    n = len(cols)//6
    if not n:
        return 0
    adj = [set() for _ in range(n)]
    for i in range(n):
        for j in range(n):
            if i != j and any(block(cols, i, j, 0) + block(cols, i, j, 1)):
                adj[i].add(j)

    base, free = 0, []
    for i in range(n):
        single = next((h for h in range(2) if block(cols, i, i, h) not in ALTSHIFT), None)
        if single is not None:
            local = block(cols, i, i, single)
            fixed = next(x for x in range(8) if rank([u ^ v for u, v in zip(local, ALT[x])]) == 3)
            selected = [i]
            base = fixed << (6*i + 3*(1-single))
            free = [6*i + 3*single+j for j in range(3)]
            measures['one'] += 1
            break
    else:
        selected = shortest_cycle(adj)
        if selected:
            halves, edges = [], []
            for j, site in enumerate(selected):
                receiving = selected[j-1]
                side = next(h for h in range(2) if any(block(cols, receiving, site, h)))
                halves.append(side)
            for j, row in enumerate(selected):
                k = (j+1) % len(selected)
                edges.append(block(cols, row, selected[k], halves[k]))
            labels = cycle_pivot(edges)
            for i, h, x in zip(selected, halves, labels):
                fixed = x ^ ALTSHIFT[block(cols, i, i, h)]
                base |= fixed << (6*i + 3*(1-h))
                free.extend(6*i + 3*h+j for j in range(3))
            measures[f'cycle {len(selected)}'] += 1
        else:
            i = next(i for i in range(n) if not adj[i])
            selected = [i]
            local = block(cols, i, i, 0) + block(cols, i, i, 1)
            v = next(v for v in range(64) if evaluate(local, v) == ((target >> (3*i)) & 7))
            base = v << (6*i)
            measures['fixed source'] += 1

    rest = [i for i in range(n) if i not in selected]
    restbits = [6*i+j for i in rest for j in range(6)]
    at_zero = evaluate(cols, base)
    fcols = [extract(evaluate(cols, base ^ (1 << j)) ^ at_zero, selected) for j in free]
    assert rank(fcols) == len(free)
    def lift(z):
        full = base | sum(((z >> j) & 1) << b for j,b in enumerate(restbits))
        wanted = extract(evaluate(cols, full) ^ target, selected)
        if free:
            y = solve_columns(fcols, wanted)
            full |= sum(((y >> j) & 1) << b for j,b in enumerate(free))
        assert extract(evaluate(cols, full) ^ target, selected) == 0
        return full
    constant = extract(evaluate(cols, lift(0)), rest)
    new_cols = [extract(evaluate(cols, lift(1 << j)), rest) ^ constant for j in range(len(restbits))]
    z = solve(new_cols, extract(target, rest) ^ constant, measures)
    answer = lift(z)
    assert evaluate(cols, answer) == target
    return answer


def checks():
    for m in MATRICES:
        assert (m in ALTSHIFT) == all(rank([a ^ b for a, b in zip(m, x)]) < 3 for x in ALT)
    for r in (1, 2, 3):
        normal = tuple((1 << i) if i < r else 0 for i in range(3))
        for m in MATRICES[1:]:
            assert rank(cycle_columns([normal, m], cycle_pivot([normal, m]))) == 6

    rng = Random(24701)
    matrix_by_rank = {r: [m for m in MATRICES if rank(m) == r] for r in (1, 2, 3)}
    cycles = 0
    for n in range(3, 17):
        for allowed in ((1,), (1,2,3), (2,), (2,3), (3,)):
            for _ in range(9):
                es = [rng.choice(matrix_by_rank[rng.choice(allowed)]) for _ in range(n)]
                assert rank(cycle_columns(es, cycle_pivot(es))) == 3*n
                cycles += 1

    measures = Counter()
    systems = 0
    for n in range(1, 11):
        for style in ('dense', 'alternating', 'acyclic', 'cycle', 'mixed'):
            for _ in range(3):
                cols = [0]*(6*n)
                for i in range(n):
                    for j in range(n):
                        for h in range(2):
                            if i == j:
                                choices = MATRICES if style == 'dense' or (style == 'mixed' and rng.randrange(4)==0) else ALT
                            elif style == 'acyclic' and j >= i or style == 'cycle' and j != (i+1)%n:
                                continue
                            elif style == 'mixed' and rng.randrange(3):
                                continue
                            else:
                                choices = MATRICES[1:]
                            a = rng.choice(choices)
                            for k in range(3):
                                cols[6*j+3*h+k] |= a[k] << (3*i)
                d = rng.randrange(1 << (3*n))
                assert evaluate(cols, solve(cols, d, measures)) == d
                systems += 1
    parity_targets = 0
    for n in (1, 2):
        for _ in range(12):
            cols = [rng.randrange(1 << (3*n)) for _ in range(6*n)]
            multiplicities = Counter(evaluate(cols, z) for z in range(1 << (6*n)))
            active = 0
            for lam in product(range(1, 8), repeat=n):
                character = sum(v << (3*i) for i, v in enumerate(lam))
                if all(not parity(lam[i] & transpose_image(cols[6*i+3*h:6*i+3*h+3], character))
                       for i in range(n) for h in (0, 1)):
                    active ^= 1
            for d in range(1 << (3*n)):
                assert multiplicities[d] % (2 << n) == active << n
                parity_targets += 1
    print('512 one-site coefficient matrices; 1,533 two-cycle normal forms;', cycles, 'long cycles')
    print(systems, 'verified coupled systems and elimination counts', dict(measures),
          ';', parity_targets, 'normalized fiber parities')


if __name__ == '__main__':
    checks()
