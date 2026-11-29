"""Exact forest interpolation, cluster boundaries, sparse row packing and dense controls."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import comb
from random import Random

from affine_clause_projections import rank, syndrome
from check_separated_coefficients_on_native_gap_sources import boundary_checks, incidence
from composed_degree_of_shared_boolean_gates import value
from cyclic_branched_link_homology import row_basis
from hard_restrictions_on_native_conjunction_chains import packed_word, source_residual
from satisfying_forest_pins_for_sparse_native_parities import (
    close_native_centers, heavy_threshold, included_indices, independent_indices, local_models,
    native_atoms, native_parity, pack_light_rows, short_path,
)


def forest_interpolation():
    rng = Random(938)
    stats = Counter()
    shapes = [((0, 1), (1, 2), (1, 3), (3, 4)),
              ((0, 1, 2),), ((0, 1, 2), (2, 3, 4)),
              ((0, 1, 2), (2, 3, 4), (0, 5, 6)),
              ((0, 1, 2), (0, 3, 4), (0, 5, 6)),
              ((0, 1, 2), (3, 4, 5)), ((0, 1, 2), (2, 3, 4, 5)),
              ((0, 1, 2, 3),), ((0, 1, 2, 3), (2, 4, 5, 6))]
    for scopes in shapes:
        n = max(max(scope) for scope in scopes)+1
        k = min(map(len, scopes))
        supports = [mask for mask in range(1 << n) if mask.bit_count() < k]
        for _ in range(18):
            rows = [tuple((1+v)*rng.choice((-1, 1)) for v in scope) for scope in scopes]
            satisfying = [x for x in range(1 << n)
                          if all(any((x >> (abs(l)-1) & 1) == int(l > 0) for l in row) for row in rows)]
            evaluations = [[int(x & m == m) for m in supports] for x in satisfying]
            for p in (2, 3, 5):
                assert len(row_basis(evaluations, p)) == len(supports)
                stats["full-rank forest and field matrices"] += 1
            row = min(rows, key=len)
            failure = lambda x: all((x >> (abs(l)-1) & 1) == int(l < 0) for l in row)
            assert all(not failure(x) for x in satisfying) and any(failure(x) for x in range(1 << n))
            stats["sharp minimum-width disappearing polynomials"] += 1
    return stats


def forest_clusters():
    stats = Counter()
    rng = Random(7294)
    length = 12
    rows = [((2*i+1)*(-1)**i, -(2*i+2), (2*i+3)*(-1)**(i//2)) for i in range(length)]
    q, adj = incidence(rows)
    for mode, anchor in product(("raw", "bare", "decorated"), range(2)):
        signals, atoms, names = native_atoms(rows, mode, anchor)
        for f, (mask, offset) in zip(signals, names):
            assert native_parity(mask, offset, atoms) == f
            stats["old signed-section atom identities"] += 1
        pool = sorted(atoms)
        for _ in range(85):
            selected = rng.sample(pool, rng.randrange(1, 5))
            mask = sum(1 << j for j in selected)
            clusters, merges = close_native_centers(q, adj, selected)
            assert len(clusters)+merges == len(selected)
            assert sum(v >= q for cluster in clusters for v in cluster) <= 5*len(selected)
            for a, b in combinations(clusters, 2):
                assert short_path(adj, {v for v in a if v < q}, {v for v in b if v < q}, 8) is None
            total = {0: {}}
            for cluster in clusters:
                assert sum(len(adj[v] & cluster) for v in cluster) == 2*(len(cluster)-1)
                local = sum(1 << j for j in selected if j in cluster)
                observable = native_parity(local, 0, atoms)
                options = {}
                for pins in local_models(rows, q, cluster):
                    bit = value(observable, packed_word(pins), 2)
                    options.setdefault(bit, pins)
                    if len(options) == 2:
                        break
                assert len(options) == 2
                total = {a ^ b: old | pins for a, old in total.items() for b, pins in options.items()}
            for bit, pins in total.items():
                assert value(native_parity(mask, 0, atoms), packed_word(pins), 2) == bit
                residual = source_residual(rows, pins)
                stats["residual subfamily boundaries"] += boundary_checks(rows, residual, rng, False)
                stats["actual parity-forcing forest assignments"] += 1
            stats["multi-cluster tests"] += int(len(clusters) > 1)
            stats["short-path merges"] += merges
    return stats


def sparse_rank_controls():
    rng = Random(287)
    stats = Counter()
    for n in (12, 28, 71, 145):
        near = [sum(1 << j for j in range(n) if abs(i-j) <= 2) for i in range(n)]
        for k in (2, 3, 5):
            for _ in range(22):
                words = []
                for i in range(n):
                    sites = {i, rng.randrange(max(1, n//10))}
                    sites.update(rng.sample(range(n), rng.randrange(k-1)))
                    words.append(sum(1 << s for s in sites))
                basis = [words[i] for i in independent_indices(words)]
                assert len(basis) == rank(words)
                degree = Counter(v for word in basis for v in included_indices(word))
                for levels in (1, 3, 5, 9):
                    d, heavy = heavy_threshold(basis, levels)
                    dyadic = sum((1 << j)*sum(c > (1 << j) for c in degree.values())
                                 for j in range(levels))
                    assert levels*d*heavy.bit_count() <= dyadic <= 2*k*len(basis)
                    independent, chosen = pack_light_rows(basis, heavy, near)
                    assert len(independent) >= len(basis)-heavy.bit_count()
                    assert len(chosen)*k*max(m.bit_count() for m in near)*d >= len(independent)
                    for a, b in combinations(chosen, 2):
                        assert all(not near[v] & (basis[b] & ~heavy) for v in included_indices(basis[a] & ~heavy))
                        stats["separated light-row comparisons"] += 1
                    stats["heavy-level and light-rank budgets"] += 1

    # Fair independent pins with probability 1/3. Every pair row shares the hub.
    for leaves in range(1, 9):
        equations = [1 | (1 << (j+1)) for j in range(leaves)]
        for rhs in (0, ((1 << leaves)-1)//3):
            solutions = [x for x in range(1 << (leaves+1)) if syndrome(x, equations) == rhs]
            numerator = 0
            for options in product((-1, 0, 1), repeat=leaves+1):
                free = options.count(-1)
                if any(all(b == -1 or x >> i & 1 == b for i, b in enumerate(options)) for x in solutions):
                    numerator += 4**free
                stats["pinned star systems"] += 1
            # A pinned hub chooses one phase; with a free hub the two compatible events overlap on no pinned leaves.
            exact = Fraction(1, 3)*Fraction(5, 6)**leaves + Fraction(2, 3)*(
                2*Fraction(5, 6)**leaves-Fraction(2, 3)**leaves)
            assert Fraction(numerator, 6**(leaves+1)) == exact
    return stats


def dense_code_control():
    stats = Counter()
    for dim in (2, 3, 4):
        n = (1 << dim)-1
        forms = [sum(1 << (j-1) for j in range(1, n+1) if j >> i & 1) for i in range(dim)]
        assert rank(forms) == dim
        for take in range(1 << dim):
            row = 0
            for i in included_indices(take):
                row ^= forms[i]
            assert row.bit_count() == ((1 << (dim-1)) if take else 0)
        for pins in range(1 << n):
            if pins.bit_count() < 1 << (dim-1):
                assert rank(row & ~pins for row in forms) == dim
                stats["dense projected full-rank matrices"] += 1
    for n in (64, 128, 256, 512, 1024):
        assert (1 << (n//8))*sum(comb(n, j) for j in range(n//4+1)) < 1 << n
        stats["linear-rate distance union bounds"] += 1
    return stats


if __name__ == "__main__":
    print("Exact vanishing degree on incidence forests", forest_interpolation())
    print("Forest closure on both native sections", forest_clusters())
    print("Dyadic packing and common hub controls", sparse_rank_controls())
    print("Dense systems that survive sparse pins", dense_code_control())
