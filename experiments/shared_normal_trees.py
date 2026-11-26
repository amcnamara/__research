"""Finite checks of SN-TREE using binary linear elimination and exact counts."""

from collections import Counter
from itertools import combinations
from random import Random


def parity(word):
    return word.bit_count() % 2


def insert(pivots, word):
    while word:
        p = word.bit_length() - 1
        if p not in pivots:
            pivots[p] = word
            return True
        word ^= pivots[p]
    return False


def basis(rows):
    pivots = {}
    for row in rows:
        insert(pivots, row)
    return list(pivots.values())


def kernel(rows, dim):
    pivots = {}
    for row in rows:
        insert(pivots, row)
    out = []
    for j in range(dim):
        if j in pivots:
            continue
        word = 1 << j
        for p in sorted(pivots):
            if parity(word & pivots[p]):
                word ^= 1 << p
        out.append(word)
    return out


def chart(normals):
    # For each normal in this plane, store its local-coordinate coefficients.
    local = {0: 0}
    for j, a in enumerate(normals):
        new = {v ^ a: c | (1 << j) for v, c in local.items()}
        assert not new.keys() & local.keys()
        local.update(new)
    return local


def compare(sites, allowed, ambient_dim):
    m = len(sites)
    charts = [chart(v) for v in sites]
    offsets = []
    dim = 0
    for v in sites:
        offsets.append(dim)
        dim += len(v)
    normals = [v for site in sites for v in site]
    w_basis = basis(sum(((v >> j) & 1) << i for i, v in enumerate(normals))
                    for j in range(ambient_dim))
    w_equations = kernel(w_basis, dim)

    edges = []
    for u, v in combinations(range(m), 2):
        common = basis(sorted(charts[u].keys() & charts[v].keys()))
        edges.append((len(common), u, v, common))
    tree = [[] for _ in sites]
    labels = list(range(m))
    tree_equations = []
    edge_rank = 0
    for weight, u, v, common in sorted(edges, key=lambda e: -e[0]):
        if labels[u] == labels[v]:
            continue
        old, new = labels[u], labels[v]
        labels = [new if c == old else c for c in labels]
        edge_rank += weight
        left_masks = [charts[u][a] for a in common]
        right_masks = [charts[v][a] for a in common]
        tree[u].append((v, left_masks, right_masks))
        tree[v].append((u, right_masks, left_masks))
        for lv, rv in zip(left_masks, right_masks):
            tree_equations.append((lv << offsets[u]) ^ (rv << offsets[v]))
    pivots = {}
    for row in tree_equations:
        assert insert(pivots, row)
        assert all(not parity(row & word) for word in w_basis)
    residual = [row for row in w_equations if insert(pivots, row)]
    k = len(residual)
    assert k == dim - edge_rank - len(w_basis)

    order = [0]
    parents = {0: -1}
    children = [[] for _ in sites]
    for v in order:
        for u, left, right in tree[v]:
            if u != parents[v]:
                order.append(u)
                parents[u] = v
                children[v].append((u, left, right))
    sig = [{a: sum(parity((a << offsets[v]) & row) << j
                   for j, row in enumerate(residual)) for a in local}
           for v, local in enumerate(allowed)]

    char_sum = 0
    for char in range(1 << k):
        totals = [{} for _ in sites]
        for v in reversed(order):
            for a in allowed[v]:
                count = -1 if parity(sig[v][a] & char) else 1
                for u, left, right in children[v]:
                    count *= sum(total for b, total in totals[u].items()
                                 if all(parity(a & lm) == parity(b & rm)
                                        for lm, rm in zip(left, right)))
                totals[v][a] = count
        char_sum += sum(totals[0].values())
    assert char_sum % (1 << k) == 0
    projected_count = char_sum // (1 << k)
    direct = 0
    for x in range(1 << ambient_dim):
        direct += all(sum(parity(x & v) << j for j, v in enumerate(site)) in table
                      for site, table in zip(sites, allowed))
    assert direct == projected_count << (ambient_dim - len(w_basis))
    return k, direct


def cyclic_obstruction(m):
    coords = [1 << i for i in range(m)]
    sites = [(coords[i], coords[(i+1) % m] ^ coords[(i+2) % m]) for i in range(m)]
    planes = [chart(v) for v in sites]
    assert all(x.keys() & y.keys() == {0} for x, y in combinations(planes, 2))
    total = len(basis(n for s in sites for n in s))
    assert total == m and sum(map(len, sites)) - total == m
    # Independently inspect every possible site split for linear separation,
    # and every site subset for rank deficiency.
    subset_rank = []
    for subset in range(1 << m):
        r = len(basis(n for i, s in enumerate(sites) if subset >> i & 1 for n in s))
        subset_rank.append(r)
        assert r >= subset.bit_count()
    full = (1 << m) - 1
    assert all(subset_rank[s] + subset_rank[full ^ s] > total for s in range(1, full))
    if m <= 7:
        k, _ = compare(sites, [{1, 2, 3} for _ in sites], m)
        assert k == m


def main():
    rng = Random(411)
    counts = Counter()
    zeroes = 0
    for _ in range(400):
        r = rng.randrange(1, 6)
        m = rng.randrange(1, 7)
        sites, allowed = [], []
        for _ in range(m):
            normals = [rng.randrange(1 << r) for _ in range(2)]
            b = basis(normals)
            sites.append(b)
            # Include genuine two-literal guards with offsets, plus arbitrary
            # tables/pinned rows for checking zero and singleton cases.
            table = set(range(1 << len(b)))
            if rng.randrange(2):
                offsets = rng.randrange(4)
                normal_map = chart(b)
                table = {a for a in table if any(
                    parity(a & normal_map[n]) ^ (offsets >> j & 1)
                    for j, n in enumerate(normals))}
            else:
                table = {a for a in table if rng.randrange(4)}
            allowed.append(table)
        k, direct = compare(sites, allowed, r)
        counts[k] += 1
        zeroes += not direct
    for b in range(1, 8):
        sites = [(1, 2 << i) for i in range(b)]
        sites += [sites[0]]
        for repeats in (0, 1):
            test = sites + sites[:repeats]
            k, direct = compare(test, [{1, 2, 3} for _ in test], b+1)
            assert k == 0 and direct == (1 << b) + 1
    for m in range(5, 12):
        cyclic_obstruction(m)
    print("400 seeded arrangements, k histogram", dict(sorted(counts.items())),
          "and", zeroes, "zero counts")
    print("14 common-normal counts and 7 cyclic obstructions passed")


if __name__ == '__main__':
    main()
