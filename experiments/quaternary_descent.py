"""Principal-minor descent, basis inclusion and projective averaging checks."""

from itertools import combinations
from random import Random
from terminal_pfaffian_minors import bits, mul, pfaffian


def scaled_pair(matrices):
    n = len(matrices[0])
    adjacency = [[] for _ in range(n)]
    for mat in matrices:
        for i, j in combinations(range(n), 2):
            if mat[i][j]:
                phase = mat[i][j] - 1  # 1, omega, omega squared are 1,2,3
                adjacency[i].append((j, phase))
                adjacency[j].append((i, phase))
    scales = {}
    for root in range(n):
        if root in scales:
            continue
        for first in range(3):
            assigned = {root: first}
            stack = [root]
            consistent = True
            while stack and consistent:
                i = stack.pop()
                for j, phase in adjacency[i]:
                    required = (-assigned[i] - phase) % 3
                    if j in assigned and assigned[j] != required:
                        consistent = False
                        break
                    if j not in assigned:
                        assigned[j] = required
                        stack.append(j)
            if consistent:
                scales.update(assigned)
                break
        else:
            return None
    return [1 + scales[i] for i in range(n)]


def augment(a, u, v):
    return [list(row) + [x, y] for row, x, y in zip(a, u, v)] + [
        u + [0, 0], v + [0, 0]]


def test_pairs(rng):
    count = scaled = 0
    for j in range(150):
        n = 3 + j % 6
        field = 2 if j % 3 == 0 else 4
        a = [[0]*n for _ in range(n)]
        for i, h in combinations(range(n), 2):
            a[i][h] = a[h][i] = rng.randrange(field)
        u = [rng.randrange(field) for _ in range(n)]
        v = [rng.randrange(field) for _ in range(n)]
        scales = [rng.randrange(1, 4) for _ in range(n)]
        for i in range(n):
            u[i] = mul(u[i], scales[i])
            v[i] = mul(v[i], scales[i])
            for h in range(n):
                a[i][h] = mul(a[i][h], mul(scales[i], scales[h]))
        wedge = [[mul(x, h) ^ mul(y, k) for k, h in zip(u, v)]
                 for x, y in zip(u, v)]
        pencil = [[[c ^ mul(t,w) for c, w in zip(row, update)]
                   for row, update in zip(a, wedge)] for t in range(4)]
        pf = [pfaffian(mat) for mat in pencil]
        inf = pfaffian(augment(a,u,v))
        pin = 3 << n
        values = [0]*5
        discrepant = 0
        for s in range(1 << n):
            active = [f(s) != 0 for f in pf] + [inf(s | pin) != 0]
            assert sum(active) in (0,4)
            for i, flag in enumerate(active):
                values[i] += flag
            discrepant += active[1] and not active[0]
        assert sum(values) == 4*(values[0] + discrepant)
        count += 1
        d = scaled_pair(pencil[:2])
        if d is not None:
            transformed = [[[mul(c, mul(d[i],d[h])) for h,c in enumerate(row)]
                            for i,row in enumerate(mat)] for mat in pencil[:2]]
            assert all(c < 2 for mat in transformed for row in mat for c in row)
            f0, f1 = map(pfaffian, transformed)
            assert all((f1(s) and (f1(s)^f0(s))) ==
                       bool(pf[1](s) and not pf[0](s)) for s in range(1 << n))
            scaled += 1
    return count, scaled


def test_bases(rng):
    nonbinary = 0
    for case in range(240):
        left = 2 + case % 3
        n = left + 2 + case % 4
        a = [[0]*n for _ in range(n)]
        b = [[0]*n for _ in range(n)]
        d = [rng.randrange(1,4) for _ in range(n)]
        for i in range(left):
            for j in range(left,n):
                if rng.randrange(2):
                    a[i][j] = a[j][i] = mul(d[i],d[j])
                b[i][j] = b[j][i] = rng.randrange(4 if case % 2 else 2)
        pa, pb = pfaffian(a), pfaffian(b)
        masks = range(1 << n)
        actual = any(pb(s) and not pa(s) for s in masks)
        if scaled_pair([b]) is None:
            nonbinary += 1
            assert actual
            continue
        qa, qb = (pfaffian([[int(x!=0) for x in row] for row in matrix])
                  for matrix in (a,b))
        for s in masks:
            assert bool(pa(s)) == bool(qa(s)) and bool(pb(s)) == bool(qb(s))
        assert actual == any(qb(s) != qb(s)*qa(s) for s in masks)
    return nonbinary


def test_lift():
    # Exact skew matching expansion with integer entries, including nonunit minors.
    def signed_pf(matrix, mask):
        if not mask:
            return 1
        i, *others = bits(mask)
        return sum((-1)**j * matrix[i][v] *
                   signed_pf(matrix,mask ^ (1<<i) ^ (1<<v))
                   for j,v in enumerate(others) if matrix[i][v])
    rng = Random(6)
    for n in range(1,7):
        for _ in range(8):
            a = [[0]*n for _ in range(n)]
            for i,j in combinations(range(n),2):
                a[i][j] = rng.randrange(-2,3)
                a[j][i] = -a[i][j]
            identity = [[int(i==j) for j in range(n)] for i in range(n)]
            block = [r + s for r, s in zip(a,identity)]
            block += [[-x for x in r+s] for r,s in zip(identity,a)]
            lhs = sum(signed_pf(a,s)**2 for s in range(1<<n) if not s.bit_count()%2)
            assert lhs == (-1)**(n*(n-1)//2) * signed_pf(block,(1<<(2*n))-1)


def main():
    rng = Random(4209)
    pencils, scaled = test_pairs(rng)
    nonbinary = test_bases(rng)
    test_lift()
    print(f"{pencils} five-direction counts, {scaled} simultaneous descents, "
          f"240 basis comparisons including {nonbinary} nonbinary numerators, "
          "48 lifted Pfaffian norm identities.")


if __name__ == "__main__":
    main()
