"""Small independent checks of clause-span decision, subspace inversion and 2-adic shifts."""

from collections import Counter
from itertools import permutations, product
from math import prod
from random import Random


def row_coordinates(rows):
    pivots, original, labels = {}, [], []
    for i, value in enumerate(rows):
        v = value
        coordinates = 0
        while v:
            pivot = v.bit_length() - 1
            if pivot not in pivots:
                label = 1 << len(original)
                original.append(i)
                pivots[pivot] = (v, coordinates ^ label)
                coordinates = label
                break
            old_v, old_coordinates = pivots[pivot]
            v ^= old_v
            coordinates ^= old_coordinates
        labels.append(coordinates)
    return original, labels


def subspaces(rank):
    zero = frozenset({0})
    seen, queue = {zero}, [zero]
    for space in queue:
        for v in range(1, 1 << rank):
            if v in space:
                continue
            larger = space | {v ^ u for u in space}
            if larger not in seen:
                seen.add(larger)
                queue.append(larger)
    return queue


def feature_on(literal, word):
    return literal == 0 or (word >> (abs(literal) - 1) & 1) == (literal > 0)


def count_oracle(n, triples):
    return sum(all(not all(feature_on(x, word) for x in t) for t in triples)
               for word in range(1 << n))


def pinned_exponent(n, forbidden):
    if 0 in forbidden or any(-x in forbidden for x in forbidden):
        return None
    return n - len(forbidden)


def two_sat(n, pins, pairs):
    implications = {x: set() for i in range(1, n + 1) for x in (i, -i)}
    for left, right in [*pairs, *((p, p) for p in pins)]:
        if left == 0 and right == 0:
            return False
        if left == 0:
            left = right
        if right == 0:
            right = left
        implications[left].add(-right)
        implications[right].add(-left)
    for pivot in implications:
        for destinations in implications.values():
            if pivot in destinations:
                destinations.update(implications[pivot])
    return all(not (-i in implications[i] and i in implications[-i])
               for i in range(1, n + 1))


def flatten(n, triples):
    triples = set(triples)
    xs, ys, zs = (sorted({t[a] for t in triples}) for a in range(3))
    a_rows = [sum(int((x, y, z) in triples) << (j * len(zs) + h)
                  for j, y in enumerate(ys) for h, z in enumerate(zs)) for x in xs]
    b_rows = [sum(int((x, y, z) in triples) << (i * len(zs) + h)
                  for i, x in enumerate(xs) for h, z in enumerate(zs)) for y in ys]
    a_basis, a_labels = row_coordinates(a_rows)
    b_basis, b_labels = row_coordinates(b_rows)
    spaces_a, spaces_b = subspaces(len(a_basis)), subspaces(len(b_basis))

    def slice_bit(u, v, z):
        return sum((xs[i], ys[j], z) in triples
                   for p, i in enumerate(a_basis) if u >> p & 1
                   for q, j in enumerate(b_basis) if v >> q & 1) & 1

    cuts = {(u, v, z): slice_bit(u, v, z)
            for u in range(1 << len(a_basis)) for v in range(1 << len(b_basis)) for z in zs}
    for i, x in enumerate(xs):
        for j, y in enumerate(ys):
            for z in zs:
                assert bool(cuts[a_labels[i], b_labels[j], z]) == ((x, y, z) in triples)
    decision = False
    for U in spaces_a:
        forbidden = {x for x, a in zip(xs, a_labels) if a not in U}
        pairs = {(y, z) for y, b in zip(ys, b_labels) for z in zs
                 if any(cuts[u, b, z] for u in U)}
        if two_sat(n, forbidden, pairs):
            decision = True
            break

    flags_a = {U: [P for P in spaces_a if P <= U] for U in spaces_a}
    flags_b = {V: [Q for Q in spaces_b if Q <= V] for V in spaces_b}
    pow_counts = Counter()
    for U in spaces_a:
        for V in spaces_b:
            z_pins = {z for z in zs if any(cuts[u, v, z] for u in U for v in V)}
            for P in flags_a[U]:
                pins = z_pins | {x for x, a in zip(xs, a_labels) if a not in P}
                c = len(U).bit_length() - len(P).bit_length()
                for Q in flags_b[V]:
                    all_pins = pins | {y for y, b in zip(ys, b_labels) if b not in Q}
                    dim = pinned_exponent(n, all_pins)
                    if dim is None:
                        continue
                    e = len(V).bit_length() - len(Q).bit_length()
                    exponent = dim + c * (c - 1) // 2 + e * (e - 1) // 2
                    pow_counts[exponent] += (-1) ** (c + e)
    return decision, pow_counts, (len(a_basis), len(b_basis))


def random_formulas():
    rng = Random(14951)
    cases = []
    for _ in range(50):
        n = rng.randrange(1, 5)
        features = [0] + [x for i in range(1, n + 1) for x in (i, -i)]
        roles = [rng.sample(features, k=rng.randint(1, min(len(features), 3)))
                 for _ in range(3)]
        triples = [x for x in product(*roles) if rng.randrange(2)]
        cases.append((n, triples))
    cases.extend([(1, [(1, 0, 0), (-1, 0, 0)]), (3, []), (2, [(0, 0, 0)])])
    for t in range(1, 4):
        triples = list(product(range(1, t + 1), range(t + 1, 2 * t + 1),
                               range(2 * t + 1, 3 * t + 1)))
        assert count_oracle(3 * t, triples) == 3 * (1 << (2 * t)) - 3 * (1 << t) + 1
        cases.append((3 * t, triples))
    rank_hist = Counter()
    residues = 0
    for n, triples in cases:
        n_models = count_oracle(n, triples)
        decision, terms, ranks = flatten(n, triples)
        assert decision == bool(n_models)
        assert sum((1 << j) * coeff for j, coeff in terms.items()) == n_models
        for k in range(1, n + 2):
            observed = sum((1 << j) * coeff for j, coeff in terms.items() if j < k)
            assert (observed - n_models) % (1 << k) == 0
            residues += 1
        rank_hist[ranks] += 1
    return len(cases), residues, sorted(rank_hist)


def verify_shifted_partitions():
    rng = Random(1711)
    cases = 0
    for m in range(3, 6):
        for pattern in product(range(2), repeat=m):
            weights = [rng.randint(4, 9) for _ in range(m)]
            deltas = [rng.choice([-2, -1, 0, 1, 2, 4]) for _ in range(m)]
            baseline = prod(3*a + d for a, d in zip(weights, deltas))
            total = sum(prod(weights[i] + deltas[i] * (((u[i] - on * u[(i+1) % m]) % 3)
                                                        == (i == 0))
                             for i, on in enumerate(pattern)) for u in product(range(3), repeat=m))
            assert total == baseline - all(pattern) * prod(deltas)
            cases += 1
    return cases


def check_orientation_minor():
    original = [(1, 2, 3), (4, 5, 6), (7, 8, 9)]
    # Underlying original variables repeat at copies 1,4,7 and 2,5.
    equalities = [(1, -4, 0), (4, -7, 0), (7, -1, 0),
                  (2, -5, 0), (5, -10, 0), (10, -2, 0)]
    rng = Random(3107)
    checks = 0
    for orientations in product(range(6), repeat=len(original)):
        source = [list(permutations(t))[which] for t, which in zip(original, orientations)]
        helpers = [tuple(rng.sample(t, 3)) for t in equalities]
        target = set(source + helpers)
        for mode in range(3):
            other = [j for j in range(3) if j != mode]
            for i, first in enumerate(source):
                for j, pair in enumerate(source):
                    assembled = list(first)
                    for col in other:
                        assembled[col] = pair[col]
                    assert (tuple(assembled) in target) == (i == j)
            checks += 1
    return checks


def verify_one_rank_bit_compiler():
    cases = 0
    for n, clauses in [(1, [(1,), (-1,)]), (2, [(1,), (2,)]), (2, [(1, 2)])]:
        source = sum(all(any(feature_on(lit, x) for lit in clause) for clause in clauses)
                     for x in range(1 << n))
        for k in range(1, n + 2):
            edges = [(2*i, 2*i+1) for i in range(n)]
            guard_blocks = [[2*i, 2*i+1] for i in range(n)]
            guard_blocks.extend([[2*(abs(lit)-1) + int(lit < 0) for lit in clause]
                                 for clause in clauses])
            vertices = 2*n
            for neighbors in guard_blocks:
                for _ in range(k):
                    edges.extend((lit_vertex, vertices) for lit_vertex in neighbors)
                    vertices += 1
            edge_masks = [(1 << u) | (1 << v) for u, v in edges]
            independent_count = 0
            bipartite_count = 0
            for subset in range(1 << vertices):
                independent_count += not any((subset & edge) == edge for edge in edge_masks)
                uncovered = sum((subset & edge) == 0 for edge in edge_masks)
                bipartite_count += 1 << (k * uncovered)
            gated_count = (1 << (vertices + k * len(edges))) + bipartite_count
            assert all((c - source) % (1 << k) == 0
                       for c in (independent_count, bipartite_count, gated_count))
            cases += 1
    return cases


if __name__ == '__main__':
    print('CNFs, modular precisions and observed rank pairs', random_formulas())
    print('positive edge-specific cyclic shifts', verify_shifted_partitions())
    print('orientation minors on occurrence copies', check_orientation_minor())
    print('rank-one precision-preserving graph compilers', verify_one_rank_bit_compiler())
