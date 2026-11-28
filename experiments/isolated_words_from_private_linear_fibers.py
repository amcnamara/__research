"""Binary private-fiber determinants, hidden guard coordinates and rank-two SAT."""

from itertools import product
from random import Random


def parity(word):
    return word.bit_count() & 1


def basis(words):
    pivots = {}
    for w in words:
        while w:
            bit = w & -w
            if bit not in pivots:
                pivots[bit] = w
                break
            w ^= pivots[bit]
    return list(pivots.values())


def kernel(rows, size):
    rows = basis(rows)
    pivots = {r & -r for r in rows}
    result = []
    for i in range(size):
        x = 1 << i
        if x in pivots:
            continue
        for r in sorted(rows, key=lambda r: r & -r, reverse=True):
            if parity(r & x):
                x ^= r & -r
        result.append(x)
    return result


def apply(rows, x):
    return sum(parity(row & x) << i for i, row in enumerate(rows))


def combine(items, mask):
    result = 0
    for i, item in enumerate(items):
        if mask >> i & 1:
            result ^= item
    return result


def transpose(rows, width):
    return [apply(rows, 1 << j) for j in range(width)]


def flatten(rows, width):
    return sum(row << (i*width) for i, row in enumerate(rows))


def unflatten(value, width, count):
    return [(value >> (i*width)) & ((1 << width)-1) for i in range(count)]


def invertible(rows):
    return int(len(basis(rows)) == len(rows))


def solve_invertible(rows, rhs):
    size = len(rows)
    mask = (1 << size)-1
    augmented = basis(row | (((rhs >> i) & 1) << size) for i, row in enumerate(rows))
    answer = 0
    for row in sorted(augmented, key=lambda r: r & -r, reverse=True):
        pivot = row & -row
        assert pivot <= mask
        if parity(row & answer) != row >> size:
            answer |= pivot
    assert apply(rows, answer) == rhs
    return answer


def random_invertible(rng, size):
    while True:
        rows = [rng.randrange(1 << size) for _ in range(size)]
        if invertible(rows):
            return rows


def outer(u, v, p):
    return flatten([v if u >> i & 1 else 0 for i in range(p)], p)


def recover_lines(updates, p):
    """Solve T W <= W on the output space, then split joint eigenspaces.

    For convenience extend T to the ambient output space. The unconstrained
    complement acts trivially on the recovered lines, since W spans its image.
    """
    orthogonal = kernel(updates, p*p)
    constraints = []
    for mat in updates:
        rows = unflatten(mat, p, p)
        for test in orthogonal:
            dual_rows = unflatten(test, p, p)
            constraints.append(flatten([apply(rows, t) for t in dual_rows], p))
    algebra = kernel(constraints, p*p)
    X = basis(col for mat in updates for col in transpose(unflatten(mat, p, p), p))
    spaces = [X]
    for op in algebra:
        T = unflatten(op, p, p)
        new_spaces = []
        for W in spaces:
            for eigenvalue in (0, 1):
                images = [apply(T, v) ^ (v if eigenvalue else 0) for v in W]
                coeffs = kernel(transpose(images, p), len(W))
                eigenspace = [combine(W, coeff) for coeff in coeffs]
                if eigenspace:
                    new_spaces.append(eigenspace)
        spaces = new_spaces
    assert len(spaces) == len(updates) and all(len(s) == 1 for s in spaces)
    directions = []
    for (u,) in spaces:
        probes = kernel([u], p)
        constraints = []
        for j in range(p):
            columns = [apply(unflatten(mat, p, p), 1 << j) for mat in updates]
            constraints.extend(apply(columns, probe) for probe in probes)
        choices = kernel(constraints, len(updates))
        assert len(choices) == 1
        d = choices[0]
        mat = unflatten(combine(updates, d), p, p)
        v = mat[(u & -u).bit_length()-1]
        assert v and outer(u, v, p) == combine(updates, d)
        directions.append((d, u, v))
    assert invertible([d for d, _, _ in directions])
    return directions


def border(A, p, free):
    rows = unflatten(A, p, p)
    for j, (u, _) in enumerate(free):
        for i in range(p):
            rows[i] |= ((u >> i) & 1) << (p+j)
    return invertible(rows + [v for _, v in free])


def finite_determinants(rng):
    queries = 0
    for p, h in [(2, 2), (3, 2), (3, 3), (4, 3)]:
        for _ in range(12):
            A = rng.getrandbits(p*p)
            updates = [(rng.randrange(1 << p), rng.randrange(1 << p)) for _ in range(h)]
            masks = [outer(u, v, p) for u, v in updates]
            for face in product((-1, 0, 1), repeat=h):
                free = [updates[i] for i, bit in enumerate(face) if bit == -1]
                on = sum(1 << i for i, bit in enumerate(face) if bit == 1)
                total = 0
                for x in range(1 << h):
                    if all(bit < 0 or ((x >> i) & 1) == bit for i, bit in enumerate(face)):
                        total ^= invertible(unflatten(A ^ combine(masks, x), p, p))
                assert border(A ^ combine(masks, on), p, free) == total
                queries += 1
    return queries


def hidden(rng):
    count = 0
    for h, p in [(2, 3), (3, 3), (3, 4), (4, 5)]:
        for _ in range(12):
            left, right = random_invertible(rng, p), random_invertible(rng, p)
            transform = random_invertible(rng, h)
            rank_one = [outer(u, v, p) for u, v in zip(left, right)]
            updates = [combine(rank_one, col) for col in transpose(transform, h)]
            secret = rng.randrange(1 << h)
            active = (1 << p)-1 ^ secret
            A = combine(rank_one, active)
            recovered = recover_lines(updates, p)
            moves = [(u, v) for _, u, v in recovered]
            assert border(A, p, moves)
            x = 0
            for i, (d, u, v) in enumerate(recovered):
                if border(A ^ outer(u, v, p), p, moves[:i]+moves[i+1:]):
                    x ^= d
            assert apply(transform, x) == secret
            # RHS can force inconsistency at every singular guard.
            rhs = combine(left, (1 << p)-1)
            y = solve_invertible(unflatten(A ^ combine(updates, x), p, p), rhs)
            words = [(g, y) for g in range(1 << h) for y in range(1 << p)
                     if apply(unflatten(A ^ combine(updates, g), p, p), y) == rhs]
            assert words == [(x, y)]
            count += 1
    return count


def rank_two_cnf(clauses):
    guards = []
    clause_blocks = []
    groups = {}
    for clause in clauses:
        group = []
        for var, passing in clause:
            i = len(guards)
            guards.append((var, passing))
            group.append(i)
            groups.setdefault(var, []).append(i)
        clause_blocks.append(group)
    n = len(guards)
    p = 2*n

    def fiber(g):
        rows = [0] * p
        target = 0
        for group in clause_blocks:
            target |= 1 << group[0]
            for j, i in enumerate(group):
                fail = ((g >> i) & 1) != guards[i][1]
                rows[i] = (1 << i) ^ (int(fail) << group[(j+1) % len(group)])
        for group in groups.values():
            for j, i in enumerate(group):
                bit = (g >> i) & 1
                rows[n+i] = 1 << (n+group[(j+bit) % len(group)])
                target |= bit << (n+i)
        return rows, target

    base, _ = fiber(0)
    ranks = [len(basis([a^b for a, b in zip(base, fiber(1 << i)[0])])) for i in range(n)]
    assert max(ranks) <= 2
    passing = set()
    for g in range(1 << n):
        rows, rhs = fiber(g)
        consistent = not any(parity(v & rhs) for v in kernel(transpose(rows, p), p))
        is_witness = (all(len({(g >> i) & 1 for i in group}) == 1 for group in groups.values())
                      and all(any(((g >> i) & 1) == guards[i][1] for i in group)
                              for group in clause_blocks))
        assert consistent == is_witness
        if consistent:
            assert invertible(rows)
            passing.add(g)
    source = {tuple(bits) for bits in product((0, 1), repeat=len(groups))
              if all(any(bits[v] == sign for v, sign in clause) for clause in clauses)}
    assert len(passing) == len(source)
    return 1 << n, len(source), max(ranks)


def main():
    rng = Random(818183)
    queries = finite_determinants(rng)
    planted = hidden(rng)
    fixtures = [[[(0, 1)], [(0, 0)]], [[(0, 1), (1, 0)], [(0, 0), (1, 1)], [(0, 1)]],
                [[(0, 1), (1, 1), (2, 0)], [(0, 0), (1, 0), (2, 1)]]]
    cases = [rank_two_cnf(clauses) for clauses in fixtures]
    assert [k for _, k, _ in cases] == [0, 1, 6]
    assert any(rank == 2 for _, _, rank in cases)
    # In the false public sector g0=u0+u1=1 the two kernels are disjoint.
    for s in range(8):
        masks = [s ^ 1, s ^ 2]
        assert all(parity((u ^ s) & 3) for u in masks)
        assert not any(all((v & ~(u^s)) == 0 for u in masks) for v in range(1, 8))
    print(f"{queries} bordered face parities, {planted} hidden-coordinate isolated decodings, "
          f"{sum(k for k, _, _ in cases)} rank-two guard fibers with 0/1/6 source words, "
          "8 false-pin kernel intersections.")


if __name__ == "__main__":
    main()
