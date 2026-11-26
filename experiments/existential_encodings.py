"""Finite checks of the existential local encoding and affine cover bound."""

from itertools import combinations, product
from random import Random


def rank(rows):
    basis = {}
    for row in rows:
        while row:
            pivot = row.bit_length() - 1
            if pivot not in basis:
                basis[pivot] = row
                break
            row ^= basis[pivot]
    return len(basis)


def deficiency(clauses):
    return max(len(chosen) - rank(v for c in chosen for v in c)
               for d in range(len(clauses) + 1)
               for chosen in combinations(clauses, d))


def gadget_test(normals):
    original = [tuple(group) for group in normals]
    next_bit = max((v.bit_length() for c in original for v in c), default=0)
    expanded = []
    for c in original:
        if len(c) <= 2:
            expanded.append(c)
            continue
        privates = [1 << (next_bit + i) for i in range(len(c) - 2)]
        next_bit += len(privates)
        expanded.extend((a, p) for a, p in zip(c[:-2], privates))
        expanded.append((c[-2], c[-1] ^ sum(privates)))
    assert deficiency(original) == deficiency(expanded)


def affine_cover_test(rng):
    boundary_dim = 3
    inner_dim = 2
    m = rng.randrange(1, 5)
    width = boundary_dim + inner_dim
    # Each packed literal stores boundary normals first, then internal, then offset.
    clauses = [[rng.randrange(1 << (width + 1)) for _ in range(2)] for _ in range(m)]
    inner_mask = (1 << inner_dim) - 1
    project = lambda lit: (lit >> boundary_dim) & inner_mask
    d = deficiency([[project(lit) for lit in c] for c in clauses])
    cubepoints = set(range(1 << boundary_dim))
    accepted = set()
    def literal(lit, x, u):
        point = x | (u << boundary_dim) | (1 << width)
        return (lit & point).bit_count() % 2

    for x in cubepoints:
        if any(all(any(literal(lit, x, u) for lit in c) for c in clauses)
               for u in range(1 << inner_dim)):
            accepted.add(x)
    certified = set()
    for choice in product(*clauses):
        if rank(project(lit) for lit in choice) != m - d:
            continue
        flat = {x for x in cubepoints if any(all(literal(lit, x, u) for lit in choice)
                                              for u in range(1 << inner_dim))}
        if flat:
            assert len(flat) >= 2 ** max(0, boundary_dim - d)
        certified |= flat
    assert certified == accepted
    if d <= 1 and accepted != cubepoints:
        bad = cubepoints - accepted
        origin = next(iter(bad))
        assert all(a ^ b ^ origin in bad for a in bad for b in bad)
    return d


def has_quotient(elements, budget):
    elements = sorted(set(elements) - {0})
    basis = {}
    for i, value in enumerate(elements):
        coeff = 1 << i
        while value:
            p = value.bit_length() - 1
            if p not in basis:
                basis[p] = (value, coeff)
                break
            old, old_coeff = basis[p]
            value ^= old
            coeff ^= old_coeff
        if not value:
            circuit = [e for j, e in enumerate(elements) if coeff >> j & 1]
            break
    else:
        return True
    if not budget or len(circuit) > 2 * budget + 2:
        return False
    a = circuit[0]
    for step in [a] + [a ^ b for b in circuit[1:]]:
        quotient = [min(e, e ^ step) for e in elements]
        if has_quotient(quotient, budget - 1):
            return True
    return False


def test_quotients():
    rng = Random(863)
    count = 0
    for ambient in (3, 4):
        all_e = list(range(1, 1 << ambient))
        spaces = {frozenset([0])}
        for e in all_e:
            spaces |= {v | frozenset(x ^ e for x in v) for v in spaces}
        codes = (range(1 << len(all_e)) if ambient == 3
                 else [rng.getrandbits(len(all_e)) for _ in range(300)])
        for code in codes:
            es = [e for i, e in enumerate(all_e) if code >> i & 1]
            minimum = ambient
            for h in spaces:
                dim = len(h).bit_length() - 1
                if dim >= minimum:
                    continue
                image = {min(e ^ x for x in h) for e in es} - {0}
                if len(image) == rank(image):
                    minimum = dim
            assert next(k for k in range(ambient + 1) if has_quotient(es, k)) == minimum
            count += 1
    return count


def table_test(rng):
    original = [rng.sample(range(5), 3) for _ in range(3)]
    expanded = []
    for i, (a, b, c) in enumerate(original):
        t = 1 << (5+i)
        expanded.extend(((1 << c, t), (1 << a, t), (1 << b, t ^ (1 << c))))
    expected = max(2*len(sub) - len({v for c in sub for v in c})
                   for k in range(4) for sub in combinations(original, k))
    assert deficiency(expanded) == expected
    for a, b, c in product(range(2), repeat=3):
        lifts = [(s, t) for s, t in product(range(2), repeat=2)
                 if c+s+t == 1 and (not s or a) and (not t or b)]
        assert bool(lifts) == bool(a or b or c)


def permutation_test(h):
    # Two rows per initial cycle. Use its first row for the left toggle,
    # its second for the right, so no swaps touch a common row.
    for mask in range(1 << (h-1)):
        successor = [i ^ 1 for i in range(2*h)]
        for j in range(h-1):
            if (mask >> j) & 1:
                a, b = 2*j+1, 2*j+2
                successor[a], successor[b] = successor[b], successor[a]
        left = set(range(2*h))
        cycles = 0
        while left:
            x = next(iter(left))
            cycles += 1
            while x in left:
                left.remove(x)
                x = successor[x]
        assert cycles == h - mask.bit_count()


def tree_test(rng, dense):
    # Independent truth-table construction of W and all tree hull projections.
    # Check the character DP against direct enumeration of original witnesses.
    n = 4 if dense else rng.randrange(2, 6)
    edges = [pair for pair in combinations(range(n), 2)
             if dense or rng.randrange(3)]
    if not dense and edges and rng.randrange(3) == 0:
        edges.append(edges[0])
    incident = [[e for e, edge in enumerate(edges) if v in edge] for v in range(n)]
    port = {(v, e): pos for v in range(n) for pos, e in enumerate(incident[v])}
    bit = lambda v, x, e: (x >> port[v, e]) & 1
    rows, hulls = [], []
    for idx in incident:
        domain = range(1 << len(idx))
        if dense:
            parity = rng.randrange(2)
            domain = [x for x in domain if x.bit_count() % 2 == parity]
            local = rng.sample(domain, 3)
        else:
            local = rng.sample(domain, rng.randrange(1, min(3, len(domain))+1))
        rows.append(set(local))
        hulls.append(set(local + ([local[0]^local[1]^local[2]] if len(local) == 3 else [])))

    def agrees(a, edge):
        u, v = edges[edge]
        return bit(u, a[u], edge) == bit(v, a[v], edge)

    w = [a for a in product(*hulls) if all(agrees(a, e) for e in range(len(edges)))]
    brute = sum(all(av in rows[v] for v, av in enumerate(a)) for a in w)
    if not w:
        assert brute == 0
        return 'empty'
    hs = [set(a[v] for a in w) for v in range(n)]
    effective = [e for e, (v, _) in enumerate(edges)
                 if len({bit(v, av, e) for av in hs[v]}) == 2]

    # Original normals in function-space coordinates on W, with constants removed.
    # A three-row site has two independent original bit coordinates on its hull.
    guards = []
    for v in range(n):
        if len(rows[v]) == 3:
            original = sorted(hulls[v])
            local_normals = []
            for j in range(len(incident[v])):
                col = sum((((av ^ original[0]) >> j) & 1) << t
                          for t, av in enumerate(original))
                if rank(local_normals + [col]) > len(local_normals):
                    local_normals.append(col)
            assert len(local_normals) == 2
            guards.append([sum(((((col >> original.index(a[v])) ^
                                 (col >> original.index(w[0][v]))) & 1) << t)
                               for t, a in enumerate(w)) for col in local_normals])
    delta = deficiency(guards)
    total, hmax = 1, 0
    unseen = set(range(n))
    while unseen:
        root = min(unseen)
        unseen.remove(root)
        order, children, tree_edges = [root], {root: []}, []
        for v in order:
            for e in effective:
                a, b = edges[e]
                child = b if a == v else a if b == v else -1
                if child in unseen:
                    unseen.remove(child)
                    children[child] = []
                    children[v].append((child, e))
                    order.append(child)
                    tree_edges.append(e)
        off = [e for e in effective if edges[e][0] in order and e not in tree_edges]
        tree = [dict(zip(order, av)) for av in product(*(hs[v] for v in order))]
        tree = [a for a in tree if all(agrees(a, e) for e in tree_edges)]
        residuals, retained = [], []
        for e in off:
            residual = sum(int(not agrees(a, e)) << i for i, a in enumerate(tree))
            if rank(residuals + [residual]) > len(residuals):
                residuals.append(residual)
                retained.append(e)
        h = len(retained)
        dim_u = len(tree).bit_length() - 1
        dim_w = len({tuple(a[v] for v in order) for a in w}).bit_length() - 1
        assert h == dim_u - dim_w <= delta + 1
        hmax = max(hmax, h)
        accumulator = 0
        for char in range(1 << h):
            values = {}
            for v in reversed(order):
                values[v] = {}
                for av in rows[v] & hs[v]:
                    signature = sum(bit(v, av, e) << j for j, e in enumerate(retained)
                                    if v in edges[e])
                    val = (-1) ** ((char & signature).bit_count() % 2)
                    for child, e in children[v]:
                        val *= sum(x for ac, x in values[child].items()
                                   if bit(child, ac, e) == bit(v, av, e))
                    values[v][av] = val
            accumulator += sum(values[root].values())
        assert accumulator % (1 << h) == 0
        total *= accumulator // (1 << h)
    assert total == brute
    return hmax


if __name__ == '__main__':
    for q in range(2, 8):
        for ls in product(range(2), repeat=q):
            good = []
            for z in product(range(2), repeat=q-2):
                if all(bit or not v for bit, v in zip(ls[:-2], z)) and (
                        ls[-2] or sum(z) % 2 == 1 ^ ls[-1]):
                    good.append(z)
            assert bool(good) == any(ls)
    tree_counts = {}
    tree_rng = Random(24)
    for trial in range(400):
        h = tree_test(tree_rng, dense=trial < 120)
        tree_counts[h] = tree_counts.get(h, 0) + 1
    print("Exact network counts by maximum omitted rank:", tree_counts)
    print(test_quotients(), 'projection parameters matched exhaustive subspaces')
    rng = Random(27)
    for h in range(2, 8):
        permutation_test(h)
    for _ in range(64):
        table_test(rng)
    print("126 promised permutations and 64 complete ternary rank comparisons passed")
    rng = Random(27)
    for _ in range(200):
        gadget_test([[rng.randrange(8) for _ in range(rng.randrange(1,5))]
                     for _ in range(3)])
    counts = {}
    for _ in range(1200):
        d = affine_cover_test(rng)
        counts[d] = counts.get(d, 0) + 1
    print("Internal deficiency counts:", dict(sorted(counts.items())))
    print("252 boundary patterns, 200 deficiency comparisons, and 1200 projections passed")
