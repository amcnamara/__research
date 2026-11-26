"""Check a width-three two-terminal defect gadget for roots 2 and 1/2."""

from fractions import Fraction
from itertools import product

# A pattern is a conjunction of signed literal values. Its associated CNF
# clause is violated exactly on the pattern. Literal identifiers start at 1.
def blocking_pattern(literals, bits):
    return tuple(lit if bit else -lit for lit, bit in zip(literals, bits))


def triggered(pattern, values):
    return all(values[abs(lit)] == int(lit > 0) for lit in pattern)


def build_bonds(reverse):
    # z = x AND (NOT y). The three last wires certify the three exact-ones.
    x, y, z, u, v, w = range(1, 7)
    triples = [(z, -x, u), (z, y, v), (u, v, w)]
    hard, bonds = [], []
    left = 7
    for triple in triples:
        for bits in product((0, 1), repeat=3):
            if sum(bits) == 1:
                continue
            pattern = blocking_pattern(triple, bits)
            hard.append(pattern)
            right = left + 1
            clauses = [(a, b, -lit) for lit in pattern
                       for a, b in ((left, -right), (-left, right))]
            bonds.append((left, right, clauses))
            left = right
    right = left + 1
    flags = (-x, -z) if reverse else (x, z)
    payload = [(a, b, flag) for flag in flags
               for a, b in ((left, right), (-left, -right))]
    payload.extend([(left, -right), (-left, right)])
    bonds.append((left, right, payload))
    assert all(len(clause) <= 3 for clause in hard)
    assert all(len(clause) <= 3 for _, _, clauses in bonds for clause in clauses)
    return hard, bonds


def transfer_at(t, reverse):
    hard, bonds = build_bonds(reverse)
    total = [0, 0]
    for bits in product((0, 1), repeat=6):
        values = dict(enumerate(bits, start=1))
        weights = [t ** sum(triggered(clause, values) for clause in hard), 0]
        for left, right, clauses in bonds:
            next_weights = [0, 0]
            for a, b in product((0, 1), repeat=2):
                values[left], values[right] = a, b
                energy = sum(triggered(clause, values) for clause in clauses)
                next_weights[b] += weights[a] * t ** energy
            weights = next_weights
        total = [old + new for old, new in zip(total, weights)]
    return total


def main():
    # At most 5 hard and 5*3 active mismatch penalties per triple,
    # plus two payload penalties. This loose bound covers each term.
    degree_bound = 3 * (5 + 5 * 3) + 2
    for reverse, (p, q) in ((False, (2, 1)), (True, (1, 2))):
        for t in (*range(degree_bound + 1), Fraction(p, q)):
            a, b = transfer_at(t, reverse)
            k = (1 - t) ** 3 * (1 - t ** 2) * (1 - t ** 3)
            assert a - b == k ** 3 * (1 - t) * (p - q * t)
            if t == 0:
                assert (a, b) == (p, 0)
        print(f'root {p}/{q}: verified both ground weights and polynomial identity')


if __name__ == '__main__':
    main()
