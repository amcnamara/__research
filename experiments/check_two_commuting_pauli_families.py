"""Exact central-sector tests, affine word construction, and both SAT printers."""

from itertools import combinations, product
from random import Random

import numpy as np

from check_qubit_thresholds_for_classical_sat_rounding import forbidden_row, hidden_scores, line_rows
from check_sharp_tripartite_costs_of_supplied_pauli_axes import determinant
from forest_phase_characters import basis
from rounding_named_pauli_clause_measurements import lines, multiply, ordinary_loss, symplectic, y_count
from scalar_words_on_two_commuting_pauli_families import scalar_word


def biclique_sectors():
    # On three qubits per party use Z, Z Z_s versus X, X Z_t.
    # Their total weights 3 and 8 give the exact top eigenvalue 25.
    even = (0, 3, 5, 6)
    minors = attained = 0
    for left, right in product(product((-1, 1), repeat=3), repeat=2):
        matrix = [[25*int(i == j) for j in range(4)] for i in range(4)]
        for col, word in enumerate(even):
            for i, j in combinations(range(3), 2):
                pair = (1 << i) | (1 << j)
                z = 1 - 2*((word & pair).bit_count() % 2)
                matrix[col][col] -= z*(1 + 2*left[i]*left[j])
                matrix[even.index(word ^ pair)][col] -= 3 + 5*right[i]*right[j]
        for size in range(1, 5):
            for indices in combinations(range(4), size):
                assert determinant([[matrix[i][j] for j in indices] for i in indices]) >= 0
                minors += 1
        attained += int(determinant(matrix) == 0)
    assert attained >= 4
    return minors, attained


def named_chiralities():
    eye = np.eye(2, dtype=complex)
    x = np.array([[0, 1], [1, 0]])
    y = np.array([[0, -1j], [1j, 0]])
    z = np.diag([1, -1])
    values = []
    for spectator in (eye, z):
        sites = [np.kron(x, eye), np.kron(y, eye), np.kron(z, spectator)]
        center = -1j*sites[0] @ sites[1] @ sites[2]
        assert set(np.real(np.diag(center))) == set(np.diag(spectator))
        identity = np.eye(4)
        matrix = np.zeros((64, 64), dtype=complex)
        for axis in sites:
            for i, j in combinations(range(3), 2):
                factors = [axis if k in (i, j) else identity for k in range(3)]
                matrix += np.kron(np.kron(*factors[:2]), factors[2])
        top = float(np.linalg.eigvalsh(matrix)[-1])
        assert abs(top - (3 if spectator is eye else 5)) < 1e-10
        values.append(round(top))
    return values


def two_families(cells, rng):
    width = 2*cells
    generators = []
    records = []
    for i in range(cells):
        left = 1 << (2*i)
        g = (3*left) << width
        h = 3*left
        k = left << width
        generators.append(g)
        records.extend([(g, h), (g, k)])
    records.extend(zip(generators, generators[1:]))
    axes = sorted({p for a, b in records for p in (a, b, a ^ b)})
    names = rng.sample(range(1, 3*len(axes)+1), len(axes))
    named = dict(zip(axes, names))
    ops = {n: (p, rng.randrange(2)) for p, n in named.items()}
    signed = []
    for a, b in records:
        ns = named[a], named[b], named[a ^ b]
        signed.append((*ns, (multiply(a, b, width)//2 + sum(ops[n][1] for n in ns)) % 2))
    return width, ops, line_rows(signed)


def two_family_words():
    rng = Random(617294)
    roots = []
    native = []
    for cells in (1, 2, 3, 8, 23):
        width, ops, clauses = two_families(cells, rng)
        word = scalar_word(clauses, width, ops)
        assert word is not None and ordinary_loss(clauses, word) == 0
        rank = len(basis(p for p, _ in ops.values()))
        assert rank == 3*cells
        if cells < 4:
            native.append(hidden_scores(clauses, word, 8874+cells))
        if cells <= 2:
            words = set()
            for seed in range(1 << (2*width)):
                shifted = {n: b ^ ((ops[n][0] & seed).bit_count() % 2) for n, b in word.items()}
                assert ordinary_loss(clauses, shifted) == 0
                words.add(tuple(shifted.values()))
            assert len(words) == 1 << rank
        roots.append((width, len(clauses), rank))
    return roots, native


def sharp_three_colors():
    real = [row for row in lines(2) if all(y_count(p, 2) % 2 == 0 for p in row[:3])]
    axes = sorted({p for row in real for p in row[:3]})
    row_colors = next(rs for rs in combinations(real, 3) if len({p for r in rs for p in r[:3]}) == 9)
    assert all(not symplectic(a, b, 2) for r in row_colors for a, b in combinations(r[:3], 2))
    assert any(all(symplectic(a, b, 2) for a, b in combinations(triple, 2))
               for triple in combinations(axes, 3))
    clauses = line_rows(real)
    assert scalar_word(clauses, 2, {a: (a, 0) for a in axes}) is None
    optimum = min(ordinary_loss(clauses, dict(zip(axes, state))) for state in product(range(2), repeat=9))
    assert optimum == 1
    return len(clauses), optimum


def local_corners():
    # Directly enumerate all 2-qubit basis cells for a commuting diagonal triple,
    # including names with constant, equal, or opposite signed measurements.
    legal = rejected = 0
    for axes in product(range(4), repeat=3):
        for flips in product(range(2), repeat=3):
            ops = {i+1: pair for i, pair in enumerate(zip(axes, flips))}
            outcomes = {tuple(((x & p).bit_count() % 2) ^ b for p, b in zip(axes, flips))
                        for x in range(4)}
            for corner in range(8):
                clause = forbidden_row((1, 2, 3), corner)
                bits = tuple(int(v < 0) for v in clause)
                if bits in outcomes:
                    try:
                        scalar_word([clause], 2, ops)
                    except ValueError:
                        rejected += 1
                    else:
                        raise AssertionError("a nonzero forbidden corner was accepted")
                else:
                    word = scalar_word([clause], 2, ops)
                    assert tuple(word.values()) in outcomes and ordinary_loss([clause], word) == 0
                    legal += 1
    return legal, rejected


if __name__ == "__main__":
    print("Biclique principal minors and attaining sectors", biclique_sectors())
    print("Tripartite top eigenvalues on the named matrices", named_chiralities())
    print("Qubits, clauses, character rank and full native scores", two_family_words())
    print("Three-color square (clauses, optimum)", sharp_three_colors())
    print("Scalar output cells and rejected forbidden projectors", local_corners())
