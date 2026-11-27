"""Controls for literal-column kernel witnesses and parity-distance certificates."""

from collections import Counter
from itertools import combinations, product
from random import Random


def literal(site, neg=False):
    return 2*site + int(neg)


def bitrow(items):
    return sum(1 << j for j in items)


def kernel(rows, ncols):
    pivots = {}
    for x in rows:
        while x and x.bit_length()-1 in pivots:
            x ^= pivots[x.bit_length()-1]
        if x:
            pivots[x.bit_length()-1] = x
    result = []
    for free in range(ncols):
        if free not in pivots:
            x = 1 << free
            for p in sorted(pivots):
                if (pivots[p] & x).bit_count() % 2:
                    x |= 1 << p
            result.append(x)
    return result


def family(side, split=False):
    assert side >= 8 and side % 4 == 0 and (not split or side >= 12)
    pins = side**2
    clauses, certificates = [], []

    def pin(i, j):
        return (i % side)*side + j % side

    for i in range(side):
        for j in range(0, side, 4):
            group = [pin(i, j+h) for h in range(4)]
            clauses.extend(tuple(literal(v) for u, v in enumerate(group) if u != missing)
                           for missing in range(4))
    for i in range(side):
        for j in range(0, side, 4):
            for slot in range(2):
                root = pin(i, j+2*slot)
                free = pins+root//2
                if split and slot == 0:
                    anchors = [pin(i, j+4+k) for k in (0, 1)]
                else:
                    anchors = [pin(i+1, j+2*slot+k) for k in (0, 1)]
                c0 = len(clauses)
                clauses.extend((literal(anchors[k]), literal(root, True), literal(free, k))
                               for k in (0, 1))
                certificates.append((anchors[0], anchors[1], c0, c0+1))
    for i in range(side):
        for j in range(side):
            root = pin(i, j)
            shift = pin(i+side//2, j+side//2)
            if split:
                if j % 2 == 0:
                    clauses.append((literal(root, True), literal(pin(i, j+1), True), literal(shift)))
                continue
            ends = [pin(i, j+1)]
            if (i+j)%2 == 0:
                ends.append(pin(i+1, j))
            clauses.extend((literal(root, True), literal(v, True), literal(shift)) for v in ends)
    return clauses, certificates


def check_family(side, split=False):
    clauses, certificates = family(side, split)
    pins = side**2
    sites = 3*pins//2
    rng = Random(side)
    order = list(range(sites))
    rng.shuffle(order)
    flips = [rng.randrange(2) for _ in order]
    rows = [[literal(order[x//2], (x%2) ^ flips[x//2]) for x in r] for r in clauses]
    scopes = [tuple(sorted(x//2 for x in r)) for r in rows]
    assert len(set(scopes)) == len(rows) == (5 if split else 7)*pins//2
    used = Counter(x for r in rows for x in r)
    assert len(used) == 2*sites
    assert max(used[2*i]+used[2*i+1] for i in range(sites)) <= 11
    basis = kernel(map(bitrow, rows), 2*sites)
    assert len(basis) == (pins//2 if split else 1)
    forms = [bitrow(j for j, col in enumerate(basis) if col >> i & 1)
             for i in range(2*sites)]
    demands = {forms[i ^ 1] for i, row in enumerate(forms) if not row}
    assert len(demands) == len(basis) and all(row.bit_count() == 1 for row in demands)
    vector = 0
    for v in basis:
        vector ^= v
    free, pinned = [], {}
    for i in range(sites):
        pair = (vector >> (2*i)) & 3
        assert pair != 0
        if pair == 3:
            free.append(i)
        else:
            pinned[i] = int(pair == 2)  # positive literal is marked for binary 10
    assert len(free) == pins//2
    for row in rows:
        flags = [not (vector >> u & 1) for u in row]
        assert sum(flags) in (1, 3)
        assert all(pinned[u//2] ^ (u%2) for u, flag in zip(row, flags) if flag)
    assert not kernel(map(bitrow, scopes), sites)
    covered = set()
    for cert in certificates:
        assert not covered.intersection(cert)
        covered.update(cert)
        result = 0
        rhs = 0
        for i in cert:
            result ^= bitrow(scopes[i])
            rhs ^= 1 ^ (sum(x%2 for x in rows[i])%2)
        assert (result, rhs) == (0, 1)
    assert len(certificates) == pins//2
    vals = {i: pinned.get(i, 0) for i in range(sites)}
    failures = sum(sum(vals[x//2] ^ (x%2) for x in row) % 2 == 0 for row in rows)
    assert failures == len(certificates)
    return len(rows), len(basis), len(free), len(certificates)


def check_colouring():
    # Edges' two literal coordinates are independent given the vertex color bits.
    for cu, cv in product(range(4), repeat=2):
        expected = cu ^ cv
        assert int(expected == 0) == int(cu == cv)
        assert min((q ^ expected).bit_count() for q in (1, 2, 3)) == int(cu == cv)
    for n, edges, optimum in ((4, tuple(combinations(range(4), 2)), 0),
                               (5, tuple(combinations(range(5), 2)), 1),
                               (6, tuple(combinations(range(6), 2)), 2)):
        results = []
        for colors in product(range(4), repeat=n):
            conflicts = sum(colors[a] == colors[b] for a, b in edges)
            zero_pairs = sum((colors[a] ^ colors[b]) == 0 for a, b in edges)
            penalty = sum(min((q ^ colors[a] ^ colors[b]).bit_count() for q in (1, 2, 3))
                          for a, b in edges)
            assert conflicts == zero_pairs == penalty
            if n == 6:
                assert sum(colors[a] == colors[b] for a, b in edges[1:]) >= 1
            results.append(conflicts)
        assert min(results) == optimum
    equality = [(i, j) for i, j in combinations(range(3), 2)]
    equality += [(i, v) for i in range(3) for v in (3, 4)]
    feasible = set()
    for colors in product(range(4), repeat=5):
        if all(colors[a] != colors[b] for a, b in equality):
            feasible.add((colors[3], colors[4]))
    assert feasible == {(i, i) for i in range(4)}


if __name__ == '__main__':
    for side in (8, 12, 16):
        print(f'L={side}, clauses/nullity/free sites/XOR distance:', *check_family(side))
        if side >= 12:
            print(f'Split L={side}, clauses/nullity/free sites/XOR distance:', *check_family(side, True))
    check_colouring()
    print('Exact coloring controls: 5,376 vertex-color assignments and 1,024 equality-gadget assignments.')
