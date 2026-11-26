"""Check the projective surplus-one recursion against complete binary cubes."""
from collections import deque
from random import Random


def dot(a, b):
    return (a & b).bit_count() % 2


def solve(rows, rhs, n):
    """Solve a binary system and also return a basis of its nullspace."""
    pivots = {}
    for row, value in zip(rows, rhs):
        while row:
            p = row.bit_length() - 1
            if p not in pivots:
                pivots[p] = (row, value)
                break
            other, b = pivots[p]
            row ^= other
            value ^= b
        if not row and value:
            return None, []

    def extend(word, homogeneous):
        for p, (row, b) in sorted(pivots.items()):
            if dot(row, word) ^ (0 if homogeneous else b):
                word ^= 1 << p
        return word

    return extend(0, False), [extend(1 << j, True) for j in range(n) if j not in pivots]


def relabel(row, basis):
    return sum(dot(row, word) << i for i, word in enumerate(basis))


def combine(mask, vectors):
    result = 0
    for i, word in enumerate(vectors):
        if mask & (1 << i):
            result ^= word
    return result


def square_nonzero(clauses):
    n = len(clauses)
    if not n:
        return 0
    first, second = zip(*clauses)
    _, null = solve(first, [0] * n, n)
    if null:
        return null[0]
    units = [solve(first, [int(i == j) for i in range(n)], n)[0] for j in range(n)]
    graph = [relabel(row, units) for row in second]
    for i, row in enumerate(graph):
        if not row & (1 << i):
            return units[i]
    best = []
    for root in range(n):
        seen = {root}
        todo = deque([[root]])
        while todo:
            path = todo.popleft()
            last = path[-1]
            for j in range(n):
                if j == last or not (graph[last] >> j) & 1:
                    continue
                if j == root:
                    if not best or len(path) < len(best):
                        best = path
                elif j not in seen:
                    seen.add(j)
                    todo.append([*path, j])
    return combine(sum(1 << j for j in best), units)


def search(clauses, time_form, depth=0):
    if not time_form:
        return None, depth
    v = square_nonzero(clauses)
    if not v:
        return None, depth
    assert all(not (dot(f, v) and dot(g, v)) for f, g in clauses)
    if dot(time_form, v):
        return v, depth
    max_depth = depth
    for i, pair in enumerate(clauses):
        for f in pair:
            if not dot(f, v):
                continue
            _, subspace = solve([f], [0], len(clauses))
            remaining = [(relabel(a, subspace), relabel(b, subspace))
                         for j, (a, b) in enumerate(clauses) if i != j]
            result, height = search(remaining, relabel(time_form, subspace), depth + 1)
            max_depth = max(height, max_depth)
            if result is not None:
                return combine(result, subspace), max_depth
    return None, max_depth


def check(clauses, r):
    time_form = 1 << r
    feasible = [x for x in range(2 << r) if all(not (dot(a, x) and dot(b, x)) for a, b in clauses)]
    finite = [x for x in feasible if x & time_form]
    infinity = [x for x in feasible if not x & time_form]
    _, perp = solve(infinity, [0] * len(infinity), r)
    result, height = search(clauses, time_form)
    assert height <= r - len(perp)
    assert (result is not None) == bool(finite)
    assert result is None or result in finite
    return height


def main():
    rng = Random(411)
    cases = 0
    heights = []
    for r in (1, 2, 3, 4, 5, 6):
        for _ in range(150):
            time_form = 1 << r
            firsts = [(1 << i) for i in range(r)] + [rng.randrange(time_form)]
            clauses = [(f | (rng.randrange(2) << r), rng.randrange(2 * time_form)) for f in firsts]
            clauses = [(b, a) if rng.randrange(2) else (a, b) for a, b in clauses]
            heights.append(check(clauses, r))
            cases += 1
    for r in range(3, 11):
        t = 1 << r
        clauses = []
        for pair in (1, 2, 3):
            a, b = [v for v in (1, 2, 3) if dot(v, pair)]
            clauses.append((a, b))
        for i in range(2, r):
            clauses.append((1 << i, t | (1 << i) | (1 << (i - 1))))
        assert check(clauses, r) == 0
    print(f'{cases} confirmed search results, plus 8 path families; maximum tested depth {max(heights)}')


if __name__ == '__main__':
    main()
