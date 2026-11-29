"""All Pauli commutator choices on a consistent and a contradictory old pivot rectangle."""

from collections import Counter
from itertools import permutations, product

from inferring_pauli_operators_from_signed_clause_parities import (
    full_literal_parities, infer, quotient_labels, support, symplectic_generators, verify,
)
from reconstructing_pauli_factors_from_received_row_planes import alternating_matrix, wedge
from rounding_named_pauli_clause_measurements import lines, multiply
from visible_sharing import kernel_basis


def local_lines():
    return [(a, b, q, h) for x, y, z, h in lines(2) for a, b, q in permutations((x, y, z))]


def add_equation(basis, mask, targets):
    while mask:
        j = mask.bit_length()-1
        if j not in basis:
            basis[j] = mask, targets
            return 0
        row, rhs = basis[j]
        mask ^= row
        targets ^= rhs
    return targets


def all_slopes(r, contradiction):
    axes = {q: i for i, q in enumerate(product(range(1, 16), repeat=r))}
    choices = list(product(range(1 << r), range(2)))
    rhs = {(h, phases): sum(((((1-d)*h + ((lam ^ (d*((1 << r)-1))) & phases).bit_count()) % 2) << i)
                             for i, (lam, d) in enumerate(choices))
           for h in (0, 1) for phases in range(1 << r)}
    basis = {}
    excluded = 0
    tests = 0
    for row in product(local_lines(), repeat=r):
        a, b, q, phases = zip(*row)
        phase = sum(h << j for j, h in enumerate(phases))
        for pair, s in product(range(2), repeat=2):
            old_h = contradiction & pair & s
            u = pair*len(axes)+axes[a]
            v = (2+pair)*len(axes)+axes[b]
            p = (4+s)*len(axes)+axes[q]
            excluded |= add_equation(basis, (1 << u) | (1 << v) | (1 << p), rhs[old_h, phase])
            tests += 1
    feasible = [c for i, c in enumerate(choices) if not ((excluded >> i) & 1)]
    assert feasible == ([(0, 0)] if not contradiction else []) + [((1 << r)-1, 1)]
    return r, contradiction, tests, feasible


def literal_rectangle(contradiction):
    names = {}
    def site(role, a, j):
        return names.setdefault((role, a, j), 1+len(names))
    rows = []
    for a, b, q, k in local_lines():
        for pair, s, j, bit in product(range(2), repeat=4):
            h = pair & s & contradiction
            u = site(pair, a, j)
            v = site(2+pair, b, j ^ bit ^ h ^ k)
            p = site(4+s, q, bit)
            rows.append((p if h else -p, u, v))
    relations = full_literal_parities(rows)
    labels, dim = quotient_labels(names.values(), relations)
    forms = kernel_basis({wedge(labels[a], labels[b], dim) for a, b, _ in rows_unsigned(rows)}, dim*(dim-1)//2)
    ranks = Counter()
    for mask in range(1 << len(forms)):
        f = 0
        for j, value in enumerate(forms):
            if (mask >> j) & 1:
                f ^= value
        comm = alternating_matrix(f, dim)
        width, gens = symplectic_generators(comm)
        images = {}
        for v, l in labels.items():
            a = 0
            for j in support(l):
                a ^= gens[j]
            images[v] = a
        basis = {}
        compatible = True
        for scope, h in relations:
            a, b, _ = scope
            phase = multiply(images[a], images[b], width)
            assert not phase % 2
            if add_equation(basis, sum(1 << (v-1) for v in scope), h ^ (phase//2)):
                compatible = False
                break
        if compatible:
            ranks[width] += 1
    assert min(ranks) == (2 if contradiction else 0)
    width, table = infer(rows)
    assert verify(rows, relations, width, table)
    return len(rows), dim, len(forms), sorted(ranks.items())


def rows_unsigned(rows):
    return (tuple(map(abs, row)) for row in rows)


if __name__ == "__main__":
    print("Feasible active-factor masks and copied-sign slopes",
          [all_slopes(r, bad) for r in (1, 2) for bad in (0, 1)])
    print("Full anonymous equations and every feasible Pauli rank",
          [literal_rectangle(bad) for bad in (0, 1)])
