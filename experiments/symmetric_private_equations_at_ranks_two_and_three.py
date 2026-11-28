"""One binary determinant per face at symmetric rank two; rank-three NAE encoding."""
from itertools import product
from random import Random

from isolated_words_from_private_linear_fibers import (
    basis, combine, flatten, invertible, kernel, outer, parity, transpose, unflatten,
)


def symmetric_factor(n, matrix):
    vectors = basis(transpose(unflatten(matrix, n, n), n))
    r = len(vectors)
    assert r <= 2
    for small in range(1 << (r*r)):
        rows = unflatten(small, r, r)
        if rows != transpose(rows, r) or not invertible(rows):
            continue
        check = 0
        for a, u in enumerate(vectors):
            for b, v in enumerate(vectors):
                if rows[a] >> b & 1:
                    check ^= outer(u, v, n)
        if check == matrix:
            return vectors, rows
    raise AssertionError('expected symmetric rank-at-most-two update')


def face_count(n, base, updates, pins):
    private = unflatten(base ^ combine(updates, sum((p == 1) << i for i, p in enumerate(pins))), n, n)
    low = []
    for i, pin in enumerate(pins):
        if pin >= 0:
            continue
        vectors, matrix = symmetric_factor(n, updates[i])
        if not vectors:
            return 0
        offset = n + len(low)
        for j, u in enumerate(vectors):
            for a in range(n):
                private[a] |= ((u >> a) & 1) << (offset+j)
        if len(vectors) == 1:
            low.append(vectors[0])
        else:
            a, b, c = matrix[0] & 1, matrix[0] >> 1, matrix[1] >> 1
            correction = [c | ((1-b) << 1), (1-b) | (a << 1)]
            low.extend(v | (q << offset) for v, q in zip(vectors, correction))
    return invertible(private + low)


def tests_symmetric(rng):
    queries = 0
    for n, h in [(3, 3), (4, 2), (5, 4)]:
        for _ in range(12):
            base = 0
            for i in range(n):
                for j in range(i, n):
                    if rng.randrange(2):
                        base |= (1 << (i*n+j)) | (1 << (j*n+i))
            updates = []
            for i in range(h):
                u, v = rng.randrange(1 << n), rng.randrange(1 << n)
                kind = rng.randrange(5)
                a = outer(u, u, n)
                b = outer(v, v, n)
                c = outer(u, v, n) ^ outer(v, u, n)
                updates.append((a, a ^ b, c, c ^ a, c ^ b)[kind])
            truth = [invertible(unflatten(base ^ combine(updates, g), n, n)) for g in range(1 << h)]
            for pins in product((-1, 0, 1), repeat=h):
                assert face_count(n, base, updates, pins) == sum(
                    t for g, t in enumerate(truth)
                    if all(p < 0 or p == (g >> i & 1) for i, p in enumerate(pins))) % 2
                queries += 1
    return queries


def encode(n, clauses, pin=None):
    occurrences = [[] for _ in range(n)]
    ordered_rows = []
    h = 0
    for clause in clauses:
        literal_row = []
        for site, switch in clause:
            occurrences[site].append(h)
            literal_row.append((h, switch))
            h += 1
        ordered_rows.append(literal_row)
    if pin is not None:
        pinned_leaf = h
        occurrences[pin[0]].append(h)
        h += 1
    links = []
    representatives = []
    for leaves in occurrences:
        if not leaves:
            representatives.append(h)
            h += 1
            continue
        representatives.append(leaves[0])
        if len(leaves) == 2:
            links.append(tuple(leaves))
        elif len(leaves) > 2:
            nodes = list(range(h, h + len(leaves) - 2))
            h += len(nodes)
            slots = [nodes[0], *nodes, nodes[-1]]
            links.extend(zip(slots, leaves))
            links.extend(zip(nodes, nodes[1:]))

    def matrix(guard):
        rows = []
        target = 0
        for clause in ordered_rows:
            a, b, c = [(guard >> i & 1) ^ s for i, s in clause]
            u, v = a ^ b, a ^ c
            k = len(rows)
            rows.extend([(u | (v << 1)) << k, (v | ((u ^ v) << 1)) << k])
            target |= 1 << k
        for a, b in links:
            k = len(rows)
            rows.append((1 ^ (guard >> a & 1) ^ (guard >> b & 1)) << k)
            target |= 1 << k
        if pin is not None:
            k = len(rows)
            rows.append((1 ^ (guard >> pinned_leaf & 1) ^ pin[1]) << k)
            target |= 1 << k
        return rows, target
    return h, representatives, matrix


def check_encoding(n, clauses, pin=None):
    h, copies, matrix = encode(n, clauses, pin)
    old_words = {w for w in range(1 << n)
                 if all(len({(w >> i & 1) ^ s for i, s in row}) == 2 for row in clauses)
                 and (pin is None or w >> pin[0] & 1 == pin[1])}
    base, _ = matrix(0)
    ranks = []
    for i in range(h):
        update = [a ^ b for a, b in zip(matrix(1 << i)[0], base)]
        assert update == transpose(update, len(update))
        ranks.append(len(basis(update)))
    assert max(ranks) <= 3
    got = []
    for guard in range(1 << h):
        rows, rhs = matrix(guard)
        consistent = not any(parity(v & rhs) for v in kernel(rows, len(rows)))
        if consistent:
            assert invertible(rows)
            got.append(sum((guard >> j & 1) << i for i, j in enumerate(copies)))
    assert sorted(got) == sorted(old_words)
    return 1 << h, len(old_words), max(ranks)


def local_rank_three_obstruction():
    by_proper_minors = {}
    full_rank = 0
    pairs = list((i, j) for i in range(3) for j in range(i, 3))
    for entries in product(range(2), repeat=len(pairs)):
        rows = [0] * 3
        for (i, j), value in zip(pairs, entries):
            if value:
                rows[i] |= 1 << j
                rows[j] |= 1 << i
        data = tuple(rows[i] >> i & 1 for i in range(3)) + tuple(
            ((rows[i] >> i & 1) * (rows[j] >> j & 1)) ^ (rows[i] >> j & 1)
            for i, j in pairs if i != j)
        assert data not in by_proper_minors
        by_proper_minors[data] = tuple(rows)
        full_rank += invertible(rows)
    assert (len(by_proper_minors), full_rank) == (64, 28)
    return full_rank


if __name__ == '__main__':
    print(f"{tests_symmetric(Random(202647))} face parities for mixed symmetric rank-one and rank-two directions.")
    print(f"All 64 symmetric three-port blocks distinguished by proper minors; {local_rank_three_obstruction()} invertible.")
    r = [(0, 0), (1, 0), (2, 0)]
    tests = [check_encoding(3, [r, [(0, 0), (1, 0), (2, 1)]]),
             check_encoding(3, [r, [(0, 0), (1, 1), (2, 0)], [(0, 0), (1, 0), (2, 1)]], (0, 0))]
    print(f"Rank-three encodings (guards examined, native words, maximum rank): {tests}.")
