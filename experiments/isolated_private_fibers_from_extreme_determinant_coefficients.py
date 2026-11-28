"""Binary bordered determinants on saturated and alternating private guard updates."""
from itertools import product
from random import Random

from isolated_words_from_private_linear_fibers import (
    apply, basis, border, combine, flatten, invertible, kernel, outer, parity,
    random_invertible, solve_invertible, transpose, unflatten,
)


def factors(matrix, n):
    rows = unflatten(matrix, n, n)
    columns = transpose(rows, n)
    vectors = basis(columns)
    # Small exact control: invert the injection from coordinates in the column basis.
    coords = {combine(vectors, x): x for x in range(1 << len(vectors))}
    dual = transpose([coords[c] for c in columns], len(vectors))
    return list(zip(vectors, dual))


def recover_planes(updates, n):
    orthogonal = kernel(updates, n*n)
    constraints = []
    for matrix in updates:
        rows = unflatten(matrix, n, n)
        for normal in orthogonal:
            constraints.append(flatten([apply(rows, t) for t in unflatten(normal, n, n)], n))
    spaces = [basis(col for matrix in updates for col in transpose(unflatten(matrix, n, n), n))]
    for operator in kernel(constraints, n*n):
        rows = unflatten(operator, n, n)
        pieces = []
        for space in spaces:
            for value in (0, 1):
                images = [apply(rows, w) ^ (w if value else 0) for w in space]
                relations = kernel(transpose(images, n), len(space))
                if relations:
                    pieces.append([combine(space, r) for r in relations])
        spaces = pieces
    guards = len(updates)
    assert len(spaces) == guards
    all_columns = [transpose(unflatten(matrix, n, n), n) for matrix in updates]
    moves = []
    for space in spaces:
        perpendicular = kernel(space, n)
        conditions = [sum(parity(normal & cols[j]) << i for i, cols in enumerate(all_columns))
                      for normal in perpendicular for j in range(n)]
        (move,) = kernel(conditions, guards)
        assert len(factors(combine(updates, move), n)) == len(space)
        moves.append(move)
    assert invertible(moves)
    return moves


def check_faces(n, base, updates, exceptions=()):
    h = len(updates)
    columns = [factors(matrix, n) for matrix in updates]
    determinants = [invertible(unflatten(base ^ combine(updates, g), n, n)) for g in range(1 << h)]
    for pins in product((-1, 0, 1), repeat=h):
        fixed = sum((p == 1) << i for i, p in enumerate(pins))
        free = [i for i, p in enumerate(pins) if p < 0 and i not in exceptions]
        bad = [i for i in exceptions if pins[i] < 0]
        answer = 0
        for values in product((0, 1), repeat=len(bad)):
            marked = fixed | sum(v << i for v, i in zip(values, bad))
            if all(columns[i] for i in free):
                answer ^= border(base ^ combine(updates, marked), n, [uv for i in free for uv in columns[i]])
        truth = sum(d for g, d in enumerate(determinants)
                    if all(p < 0 or p == (g >> i & 1) for i, p in enumerate(pins))) % 2
        assert answer == truth
    return 3**h


def alternating(n, rng):
    value = 0
    for a in range(n):
        for b in range(a):
            if rng.randrange(2):
                value |= (1 << (a*n+b)) | (1 << (b*n+a))
    return value


def main():
    rng = Random(4317)
    queries = mixed = 0
    for n, guards in [(4, 2), (6, 3), (8, 4)]:
        for _ in range(12):
            updates = []
            for i in range(guards):
                a, b = rng.randrange(1 << n), rng.randrange(1 << n)
                updates.append(outer(a, b, n) ^ outer(b, a, n))
            base = alternating(n, rng)
            queries += check_faces(n, base, updates)
            # Pin a possibly high-rank alternating direction. Both specialized
            # constant matrices preserve the square identity for the low-rank updates.
            bad = alternating(n, rng)
            mixed += check_faces(n, base, [*updates[:2], bad], exceptions=(2,))

    hidden = 0
    for sizes in [(2, 2), (2, 1, 2), (2, 4), (1, 2, 1)]:
        n = sum(sizes)
        h = len(sizes)
        for _ in range(8):
            left, right = random_invertible(rng, n), random_invertible(rng, n)
            lines = []
            pos = 0
            for size in sizes:
                directions = [outer(left[j], right[j], n) for j in range(pos, pos+size)]
                lines.append(combine(directions, (1 << size)-1))
                pos += size
            change = random_invertible(rng, h)
            updates = [combine(lines, col) for col in transpose(change, h)]
            secret = rng.randrange(1 << h)
            base = combine(lines, ((1 << h)-1) ^ secret)
            moves = recover_planes(updates, n)
            recovered = [combine(updates, m) for m in moves]
            assert set(recovered) == set(lines)
            columns = [factors(matrix, n) for matrix in recovered]
            answer = 0
            for i, direction in enumerate(recovered):
                if border(base ^ direction, n, [uv for j, group in enumerate(columns) if j != i for uv in group]):
                    answer ^= moves[i]
            assert apply(change, answer) == secret
            rhs = combine(left, (1 << n)-1)
            rows = unflatten(base ^ combine(updates, answer), n, n)
            y = solve_invertible(rows, rhs)
            assert [(g, v) for g in range(1 << h) for v in range(1 << n)
                    if apply(unflatten(base ^ combine(updates, g), n, n), v) == rhs] == [(answer, y)]
            hidden += 1
    # Alternating dilation of diag(t,1+t): rank-four update; both bit fibers singular.
    n = 4
    parts = [outer(1 << i, 1 << (i+2), n) ^ outer(1 << (i+2), 1 << i, n) for i in range(2)]
    direction = parts[0] ^ parts[1]
    assert border(parts[1], n, factors(direction, n)) == 1
    assert not any(invertible(unflatten(parts[i], n, n)) for i in range(2))
    assert check_faces(n, parts[1], [direction], (0,)) == 3
    print(f"{queries} alternating face parities, {mixed} specialized high-rank face parities.")
    print(f"{hidden} hidden mixed-rank bases and full private words recovered; rank-four failure verified.")


if __name__ == '__main__':
    main()
