"""Exact Fourier counts on parity spins; rank threshold and local reservoir checks."""

from itertools import combinations, product
from random import Random

from prime_cancellation import graph_rows
from prime_moment_obstruction import image, violation
from quadratic_pair_dichotomy import rank


def affine_fiber(columns, target):
    pivots, kernel = {}, []
    for j, value in enumerate(columns):
        support = 1 << j
        while value and value.bit_length() in pivots:
            delta, word = pivots[value.bit_length()]
            value ^= delta
            support ^= word
        if value:
            pivots[value.bit_length()] = value, support
        else:
            kernel.append(support)
    base = 0
    while target and target.bit_length() in pivots:
        delta, word = pivots[target.bit_length()]
        target ^= delta
        base ^= word
    if target:
        return None
    return base, kernel


def signed_sum(q, base, basis):
    constant = q(base)

    def value(w):
        return q(w ^ base) ^ constant

    def polar(u, v):
        return value(u ^ v) ^ value(u) ^ value(v)

    basis = list(basis)
    factor = (-1) ** constant
    while basis:
        u = basis.pop()
        at = next((i for i, v in enumerate(basis) if polar(u, v)), None)
        if at is None:
            if value(u):
                return 0
            factor *= 2
            continue
        v = basis.pop(at)
        factor *= -2 if value(u) and value(v) else 2
        basis = [w ^ (u if polar(v, w) else 0) ^ (v if polar(u, w) else 0) for w in basis]
    return factor


def count(rows, groups, columns, target):
    fiber = affine_fiber(columns, target)
    if fiber is None:
        return 0
    total = 0
    cuts = 1 << max(0, len(groups)-1)
    for subset in range(cuts):
        side = image(groups, subset)

        def cut(x):
            return (x & side & image(rows, x & ~side)).bit_count() % 2

        total += signed_sum(cut, *fiber)
    assert total % cuts == 0
    return total // cuts


def legal(rows, groups, x):
    odd = violation(rows, x)
    return all((odd & block).bit_count() % 2 == 0 for block in groups)


def reservoir(q):
    # Each cell has a dedicated isolate and one matching endpoint for each other cell.
    cells = [[i] for i in range(q)]
    edges = []
    n = q
    for i, j in combinations(range(q), 2):
        cells[i].append(n)
        cells[j].append(n+1)
        edges.append((n,n+1))
        n += 2
    return graph_rows(n, edges), cells, edges


def check_reservoir():
    checked = 0
    for q in range(1, 7):
        rows, cells, edges = reservoir(q)
        typ = {v:i for i, cell in enumerate(cells) for v in cell}
        edge = {(typ[u],typ[v]): (u,v) for u,v in edges}
        for s, c in product(range(1 << q), repeat=2):
            need = [i for i in range(q) if s & c & (1 << i)]
            if len(need) % 2:
                continue
            chosen = [cell[0] for i,cell in enumerate(cells) if s & ~c & (1 << i)]
            for i,j in zip(need[::2],need[1::2]):
                chosen.extend(edge[i,j])
            word = sum(1 << v for v in chosen)
            assert all((rows[v] & word).bit_count() % 2 == (c >> typ[v] & 1) for v in chosen)
            assert image([1 << typ[v] for v in range(len(rows))], word) == s
            checked += 1
    return checked


def check_counts(rng):
    checks = 0
    for n in range(2, 11):
        b = min(4, n)
        for _ in range(6):
            owners = [i % b for i in range(n)]
            rng.shuffle(owners)
            groups = [sum(1 << j for j, i in enumerate(owners) if i == a) for a in range(b)]
            rows = graph_rows(n, [e for e in combinations(range(n),2) if
                                  owners[e[0]] != owners[e[1]] and rng.randrange(2)])
            labels = [rng.randrange(8) for _ in rows]
            explicit = [0]*8
            for x in range(1 << n):
                if legal(rows, groups, x):
                    explicit[image(labels,x)] += 1
            assert [count(rows,groups,labels,t) for t in range(8)] == explicit
            checks += 8
    return checks


def check_threshold(rng):
    counts = 0
    groups = [7,56,448]
    for _ in range(40):
        rows = [0]*9
        for a,b in combinations(range(3),2):
            if rng.randrange(4) == 0:
                continue
            block = [0]*3
            while rank(block) != 3:
                block = [rng.randrange(8) for _ in range(3)]
            for i,row in enumerate(block):
                rows[3*a+i] |= row << (3*b)
                for j in range(3):
                    rows[3*b+j] |= ((row >> j) & 1) << (3*a+i)
        labels = [rng.randrange(8) for _ in rows] if counts % 16 else [1,0,0,2,0,0,4,0,0]
        assert all(count(rows,groups,labels,t)>0 for t in range(8) if affine_fiber(labels,t))
        counts += 8
    for k in range(2, 8):
        rho = k-1
        rows = [1 << (rho+i) for i in range(rho)] + [1 << i for i in range(rho)]
        groups2 = [(1 << rho)-1, ((1 << rho)-1) << rho]
        # x_0=y_0=1, and x_1,...,x_(rho-1)=0.
        labels = [1] + [1 << (1+i) for i in range(1,rho)] + [2]+[0]*(rho-1)
        assert affine_fiber(labels,3) and count(rows,groups2,labels,3) == 0
    return counts


if __name__ == '__main__':
    rng = Random(2486)
    print(check_reservoir(), 'explicit local lifts;', check_counts(rng), 'independent exact counts;',
          check_threshold(rng), 'rank-three label targets and six sharp two-block obstructions')
