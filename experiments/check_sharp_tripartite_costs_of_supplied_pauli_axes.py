"""Exact integer spectra, printed thresholds and genuine full three-copy scores."""

from fractions import Fraction
from itertools import combinations, product
from random import Random

from check_dimension_independent_pauli_clause_rounding import linked_axes
from check_qubit_thresholds_for_classical_sat_rounding import hidden_scores
from rounding_an_almost_commuting_pauli_clause_table import cover_word
from rounding_named_pauli_clause_measurements import ordinary_loss, symplectic


def determinant(matrix):
    if not matrix:
        return 1
    return sum((-1)**i * term * determinant([row[:i]+row[i+1:] for row in matrix[1:]])
               for i, term in enumerate(matrix[0]) if term)


def full_block(wx, wy, wz, signature=(1, 1, 1)):
    even = (0, 3, 5, 6)
    result = [[0]*4 for _ in even]
    for col, mask in enumerate(even):
        for i, j in combinations(range(3), 2):
            pair = (1 << i) | (1 << j)
            z = 1-2*((mask & pair).bit_count() % 2)
            sign = signature[i]*signature[j]
            result[col][col] += sign*wz*z
            result[even.index(mask ^ pair)][col] += sign*(wx-wy*z)
    return result


def char_at(matrix, value):
    return determinant([[value*int(i == j)-x for j, x in enumerate(row)]
                        for i, row in enumerate(matrix)])


def spectra():
    two = scalar_three = mixed_three = 0
    for u, v in product(range(12), repeat=2):
        matrix = full_block(v, 0, u)
        for z in (-13, -4, 0, 1, 12):
            assert char_at(matrix, z) == (z+u+v)**2 * ((z-u-v)**2-4*(u*u-u*v+v*v))
            two += 1
    for a, b, c in product(range(6), repeat=3):
        total = a+b+c
        discriminant = a*a+b*b+c*c-a*b-b*c-c*a
        scalar = full_block(a, b, c)
        mixed = full_block(a, b, c, (1, 1, -1))
        # The symmetric two-double-word coordinate is deliberately unnormalized.
        x, y = a-b, a+b
        reduced = [[-c, x, -2*x], [x, 3*c, -2*y], [-x, -y, y-c]]
        for z in (-8, -3, 1, 7):
            assert char_at(scalar, z) == (z+total)**2 * ((z-total)**2-4*discriminant)
            assert char_at(mixed, z) == (z+total)*char_at(reduced, z)
            scalar_three += 1
            mixed_three += 1
    return two, scalar_three, mixed_three


def add(a, b, multiplier=1):
    c = dict(a)
    for k, value in b.items():
        c[k] = c.get(k, 0) + multiplier*value
    return {k: v for k, v in c.items() if v}


def mul(a, b):
    out = {}
    for (x, z), v in a.items():
        for (y, w), u in b.items():
            label = x ^ y, z ^ w
            sign = 1-2*((z & y).bit_count() % 2)
            out[label] = out.get(label, 0) + sign*v*u
    return {k: v for k, v in out.items() if v}


def wide_pauli_relations():
    rng = Random(60181)
    unit = {(0, 0): 1}
    tests = 0
    for width in (1, 2, 4, 7, 16, 41):
        for _ in range(32):
            p = rng.randrange(1, 1 << (2*width))
            q = rng.randrange(1, 1 << (2*width))
            while not symplectic(p, q, width):
                q = rng.randrange(1, 1 << (2*width))
            u, v = rng.randint(0, 13), rng.randint(0, 13)
            op = {}
            for label, weight in ((p, u), (q, v)):
                x, z = divmod(label, 1 << width)
                signs = rng.choices((-1, 1), k=3)
                for i, j in combinations(range(3), 2):
                    key = ((x << (i*width)) ^ (x << (j*width)),
                           (z << (i*width)) ^ (z << (j*width)))
                    phase = (-1)**((x & z).bit_count() % 2)
                    op = add(op, {key: signs[i]*signs[j]*phase}, weight)
            centered = add(op, unit, -u-v)
            quadratic = add(mul(centered, centered), unit, -4*(u*u-u*v+v*v))
            assert not mul(add(op, unit, u+v), quadratic)
            tests += 1
    return tests


def native_threshold():
    results = []
    for cells in (2, 4, 9):
        base, width, ops = linked_axes(cells)
        rows = []
        for start in range(0, len(base), 152):
            block = base[start:start+152]
            rows.extend(block + block[-4:]*37)
        occurrences = sum(bool(ops[abs(v)][0] >> width) for row in rows for v in row)
        one = Fraction(occurrences, 6*len(rows))
        delta = 1-(1-one)**3
        assert one == Fraction(2, 75) and delta == Fraction(32858, 421875)
        assert delta < Fraction(1, 12) and 0 < 1-4*delta and (1-4*delta)**2 < Fraction(1, 2)
        word, expectation, cover, _ = cover_word(rows, width, ops)
        loss = ordinary_loss(rows, word)
        assert loss == cells and 8*loss <= expectation and 2*expectation <= cover
        assert Fraction(loss, len(rows)) <= Fraction(9, 8)*delta < Fraction(3, 32)
        native = hidden_scores(rows, word, 5666) if cells == 2 else []
        results.append((width, len(rows), loss, native))
    return results


def weighted_frame():
    tests = 0
    for size, n_z in ((5, 0), (7, 2), (11, 7), (16, 16)):
        rows = [(i, size+(i+l) % size, 2*size+(i+2*l) % size)
                for l in range(5) for i in range(size)]
        counts = [sum(name in row for row in rows) for name in range(3*size)]
        assert set(counts) == {5}
        assert sum(counts[:n_z]) == 5*n_z and sum(counts[n_z:size]) == 5*(size-n_z)
        tests += len(rows)
    # A rational eigenvector at equal weights gives the individual error 1/6.
    amps = (3, 1, 1, 1)
    for name in ((1, 0, 0), (0, 0, 1)):
        matrix = full_block(*name)
        score = sum(amps[i]*matrix[i][j]*amps[j] for i, j in product(range(4), repeat=2))
        assert Fraction(1, 2)-Fraction(score, 6*sum(a*a for a in amps)) == Fraction(1, 6)
    return tests


if __name__ == "__main__":
    print("Pair, scalar-triple and mixed-triple polynomial evaluations", spectra())
    print("Signed Pauli operator identities through 41 qubits per party", wide_pauli_relations())
    print("Actual degree-five sharpness rows", weighted_frame())
    print("Full three-copy threshold, native sizes and verified ordinary losses", native_threshold())
