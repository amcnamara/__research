"""Exact gated-loss identities, double-cover components, and signed gap bounds."""

from fractions import Fraction as F
from itertools import combinations, product


def raw_scores(rows, left, right):
    values = [(left[i] ^ a, right[j] ^ b, right[k] ^ c) for i, j, k, a, b, c in rows]
    m = len(rows)
    raw = F(sum(sum(x) == 2 for x in values), 3 * m)
    xor = F(sum(sum(x) % 2 == 0 for x in values), m)
    gated = F(sum(x and y != z for x, y, z in values), m)
    p = sum((-1)**x + (-1)**(y ^ z) for x, y, z in values)
    assert gated - xor / 2 == F(-p, 4*m)
    return raw, xor, gated


def ports(rows, left, scaffold):
    result = [[] for _ in range(3)]
    for (j, k), sign in zip(combinations(range(3), 2), scaffold):
        result[j].append((k, sign))
        result[k].append((j, sign))
    for i, j, k, a, b, c in rows:
        if left[i] ^ a:
            result[j].append((k, b ^ c))
            result[k].append((j, b ^ c))
        else:
            result[j].append((j, 0))
            result[k].append((k, 0))
    degree = max(map(len, result))
    for j, row in enumerate(result):
        row.extend([(j, 0)] * (degree - len(row)))
    return result, degree


def components(port_list):
    vertices = {(j, t) for j in range(3) for t in range(2)}
    sizes = []
    while vertices:
        start = vertices.pop()
        todo = [start]
        size = 0
        while todo:
            j, t = todo.pop()
            size += 1
            for k, s in port_list[j]:
                nxt = (k, s ^ t)
                if nxt in vertices:
                    vertices.remove(nxt)
                    todo.append(nxt)
        sizes.append(size)
    return sorted(sizes)


def determinant(mat):
    if not mat:
        return 1
    return sum((-1)**j * entry * determinant([r[:j] + r[j + 1:] for r in mat[1:]])
               for j, entry in enumerate(mat[0]))


def main():
    words = switches = splits = minors = 0
    for far in (False, True):
        rows = []
        for i, j, k in ((0, 0, 1), (0, 1, 2), (1, 0, 2), (1, 1, 2)):
            for a, b, c in product(range(2), repeat=3):
                if far or (a ^ b ^ c) == 1:
                    rows.append((i, j, k, a, b, c))
        for left in product(range(2), repeat=2):
            for right in product(range(2), repeat=3):
                raw, xor, gated = raw_scores(rows, left, right)
                assert raw == xor / 4 == gated / 2
                if far:
                    assert gated == F(1, 4)
                words += 1
            for scaffold in product(range(2), repeat=3):
                ps, d = ports(rows, left, scaffold)
                balanced = any(all((right[j] ^ right[k]) == s for j in range(3) for k, s in ps[j])
                               for right in product(range(2), repeat=3))
                assert components(ps) == ([3, 3] if balanced else [6])
                if far:
                    assert not balanced
                splits += balanced
                switches += 1
                signed = [[F(j == k) - F(sum((-1)**s for nbr, s in ps[j] if nbr == k), d)
                           for k in range(3)] for j in range(3)]
                least_wrong = min(F(sum((right[j] ^ right[k]) != s for j in range(3) for k, s in ps[j]), 3*d)
                                  for right in product(range(2), repeat=3))
                gap = F(3, d)  # unnormalized triangle has Laplacian gap 3
                for k in range(1, 4):
                    for subset in combinations(range(3), k):
                        mat = [[signed[i][j] - (least_wrong * gap / 5 if i == j else 0)
                                for j in subset] for i in subset]
                        assert determinant(mat) >= 0
                        minors += 1
    assert splits
    print(f"{words} native/gate comparisons; {switches} switch settings, {splits} split covers; "
          f"{minors} exact signed-gap principal minors")


if __name__ == '__main__':
    main()
