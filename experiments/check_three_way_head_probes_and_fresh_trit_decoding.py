"""Verify every residue on small printed CNFs and the trit decoder with asymmetric errors."""

from collections import Counter
from fractions import Fraction
from itertools import product
from random import Random

from z3 import Bool, Not, Or, Solver, sat, unsat

from encoding_five_occurrence_sat_in_two_and_three_clause_scopes import literal_row
from one_positive_seed_in_the_signed_sat_ring import read_split
from three_way_sat_seed_probes import decode_seed_replies, hash_branches, seed_probe


def z3_formula(rows):
    names = {abs(v): Bool("v"+str(abs(v))) for row in rows for v in row}
    solver = Solver()
    solver.add(*(Or(*(names[abs(v)] if v > 0 else Not(names[-v]) for v in row)) for row in rows))
    return solver, names


def dot(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True)) % 3


def hash_circuits():
    count = 0
    for n in (1, 2, 3):
        contact = None
        for r in product(range(3), repeat=n):
            branches = hash_branches([], r)
            topology = [tuple(tuple(map(abs, row)) for row in branch) for branch in branches]
            assert contact is None or topology == contact
            contact = topology
            for j, branch in enumerate(branches):
                solver, names = z3_formula(branch)
                for word in product(range(2), repeat=n):
                    args = [names[k] if value else Not(names[k]) for k, value in enumerate(word, 1)]
                    got = solver.check(*args)
                    assert got == (sat if dot(r, word) == j else unsat)
                    count += 1
    return count


def one_seed_probes():
    word = (1, 0, 1)
    good = sum(v << j for j, v in enumerate(word))
    formula = [literal_row((1, 2, 3), h) for h in range(8) if h != good]
    count = 0
    sizes = []
    geometry = None
    for r in ((0, 0, 0), (0, 2, 1), (1, 2, 1), (2, 1, 2)):
        parent = seed_probe(formula, r)
        contacts = [tuple(map(abs, row)) for row in parent]
        assert geometry is None or geometry == contacts
        geometry = contacts
        assert sum(all(v > 0 for v in row) for row in parent) == 1
        assert set(Counter(abs(v) for row in parent for v in row).values()) == {5}
        work, owner, _ = read_split(parent)
        root, = (row for row in work if all(v > 0 for v in row))
        frequencies = Counter(abs(v) for row in work for v in row)
        lengths = [frequencies[owner[k]] for k in parent[0]]
        assert set(root) == {owner[k] for k in parent[0]}
        assert lengths[2]-lengths[1] == lengths[1]-lengths[0] == 3
        solver, names = z3_formula(parent)
        for j, v in enumerate(parent[0]):
            assert solver.check(names[v]) == (sat if dot(r, word) == j else unsat)
            count += 1
        sizes.append((len(parent), lengths, dot(r, word)))
    return count, sizes


def squared_character(table, x):
    """Squared modulus of an exactly rational weighted sum of third roots of unity."""
    counts = [Fraction(), Fraction(), Fraction()]
    for r, law in table.items():
        for j, probability in enumerate(law):
            counts[(j-dot(x, r)) % 3] += probability/len(table)
    a, b = counts[0]-counts[2], counts[1]-counts[2]
    return a*a-a*b+b*b


def fourier_controls():
    masses = checks = 0
    for n in (1, 2, 3):
        addresses = list(product(range(3), repeat=n))
        for witness in product(range(2), repeat=n):
            for symmetric in (False, True):
                table = {}
                for i, r in enumerate(addresses):
                    correct = dot(r, witness)
                    away = 5 if symmetric else (3*i+2) % 11
                    distribution = [0, 0, 0]
                    for offset, weight in enumerate((14, away, 10-away)):
                        distribution[(correct+offset) % 3] = Fraction(weight, 24)
                    table[r] = distribution
                spectrum = {a: squared_character(table, a) for a in addresses}
                gamma2 = ((3*Fraction(14, 24)-1)/2)**2
                assert spectrum[witness] >= gamma2 and sum(spectrum.values()) <= 1
                if symmetric:
                    assert spectrum[witness] == gamma2
                for k in range(n+1):
                    suffixes = list(product(range(3), repeat=n-k))
                    for prefix in product(range(3), repeat=k):
                        energy = sum(spectrum[prefix+t] for t in suffixes)
                        measured = sum(squared_character({r[:k]: law for r, law in table.items() if r[k:] == t},
                                                        prefix) for t in suffixes)/len(suffixes)
                        assert energy == measured
                        checks += 1
                masses += len(spectrum)
    rng = Random(64817)
    x = (1, 0, 1, 1)
    def biased(r):
        truth = dot(r, x)
        if rng.randrange(5):
            return truth
        return (truth+1+(sum(r) % 2)) % 3
    got, calls = decode_seed_replies(len(x), biased, lambda candidate: candidate == x, Fraction(7, 15), rng)
    assert got == x
    addresses = list(product(range(3), repeat=len(x)))
    blind = {r: (Fraction(1, 3),)*3 for r in addresses}
    assert squared_character(blind, x) == 0
    return masses, checks, calls


if __name__ == "__main__":
    print("All conditional mod-three values on actual fixed-contact clauses", hash_circuits(), flush=True)
    print("Named roots of a proper exact-five seed under SAT checking", one_seed_probes(), flush=True)
    print("Exact Fourier powers, paired-prefix identities and fresh asymmetric replies", fourier_controls())
