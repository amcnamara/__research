"""Independent finite check of the projected-support argument.

The menus need not be downsets. Keep linear combinations whose product
fits after cancellation, even if none of the basis products fits.
"""

from itertools import product
from random import Random


def add(v, w, c, p):
    for i, a in w.items():
        b = (v.get(i, 0) + c * a) % p
        if b:
            v[i] = b
        else:
            v.pop(i, None)


def insert(basis, v, p):
    v = v.copy()
    while v:
        i = max(v)
        if i not in basis:
            a = pow(v[i], -1, p)
            basis[i] = {k: x * a % p for k, x in v.items()}
            return True
        add(v, basis[i], -v[i], p)
    return False


def operators(n):
    ops = []
    for j, b in product(range(n), [1, 2]):
        step = 3**j
        col = []
        for i in range(3**n):
            a = (i // step) % 3
            col.append(i + step * b if a == 0 else i if a == b else None)
        ops.append(col)
    return ops


def product_line(row, op, p):
    out = {}
    for i, v in row.items():
        j = op[i]
        if j is not None:
            add(out, {j: v}, 1, p)
    return out


def intersection(rows, S, p):
    # Cancel the coordinates outside S first. Return a basis inside S.
    outside = {}
    inside = {}
    for raw in rows:
        v = raw.copy()
        while residual := v.keys() - S:
            i = max(residual)
            if i not in outside:
                a = pow(v[i], -1, p)
                outside[i] = {k: x * a % p for k, x in v.items()}
                break
            add(v, outside[i], -v[i], p)
        else:
            insert(inside, v, p)
    return inside


def close(n, forbidden, S, p, ops):
    basis = {}
    for j in range(n):
        a = 3**j
        v = {a: 1, 2 * a: 1, 0: p - 1}
        if v.keys() <= S:
            insert(basis, v, p)
    for c in forbidden & S:
        insert(basis, {c: 1}, p)
    cancel = False
    changed = True
    while changed:
        changed = False
        for op in ops:
            allrows = [product_line(r, op, p) for r in basis.values()]
            free = intersection(allrows, S, p)
            plain = {}
            for v in allrows:
                if v.keys() <= S:
                    insert(plain, v, p)
            for v in plain.values():
                changed |= insert(basis, v, p)
            for v in free.values():
                if insert(basis, v, p):
                    cancel = changed = True
    return basis, cancel


def check(p, iters=120):
    gen = Random(1876)
    ops = {i: operators(i) for i in (2, 4)}
    # A is inconsistent. B has either one or two solutions, or none.
    a = {4, 5, 7, 8}
    survivor = contradiction = cancellation = new = project = 0
    for t in range(iters):
        b = [{4, 5, 7}, {4, 8}, a][t % 3]
        S = {0, *a, *(9 * x for x in b)}
        S.update(i for i in range(81) if gen.randrange(10) < 2 + (t % 7))
        # Sometimes keep the entire pure product menus except
        # one complementary literal. No divisibility closure is imposed.
        if t % 4 == 0:
            S.update(range(9))
            S.update(range(0, 81, 9))
            S.discard(2)
        A = {x % 9 for x in S}
        B = {x // 9 for x in S}
        ax = a | {9 * x for x in b}
        M, c = close(4, ax, S, p, ops[4])
        left, _ = close(2, a, A, p, ops[2])
        right, _ = close(2, b, B, p, ops[2])
        cancellation += c
        if 0 in M:
            assert 0 in left or 0 in right
            contradiction += 1
        for side, side_space, pure, scale in [
            (left, right, set(range(0, 81, 9)), 9),
            (right, left, set(range(9)), 1),
        ]:
            if 0 in side:
                continue
            survivor += 1
            V = intersection(M.values(), pure, p)
            for v in V.values():
                image = {i // scale: r for i, r in v.items()}
                assert not insert(side_space, image, p)
                project += 1
        if t % 5 == 0:
            T = {x + 9 * y for x in A for y in B}
            tensor, _ = close(4, ax, T, p, ops[4])
            assert len(T) - len(tensor) == (len(A) - len(left)) * (len(B) - len(right))
            new += 1
    assert min(survivor, contradiction, cancellation, new, project) > 0
    print(
        "field",
        p,
        "tables",
        iters,
        "unrefuted marginals",
        survivor,
        "joint refutations",
        contradiction,
        "cancellations",
        cancellation,
        "projected lines",
        project,
        "rectangles",
        new,
    )


if __name__ == "__main__":
    for p in (2, 3, 5):
        check(p)
