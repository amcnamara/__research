"""Audit the literal proof gates and their coefficient budget along complete polynomial lines."""

from collections import Counter
from random import Random

from check_the_error_cost_of_short_clause_refutations import printed_squares
from refuting_one_split_parity_square_in_classical_clause_variables import (
    SquareRefutation, evaluate_certificate, legal_atoms,
)


def audit():
    prime = 2**61 - 1
    rng = Random(299147)
    checks = names = conflict_leaves = node_count = 0
    outcomes = set()
    for copies, contradictory, block in ((1, 1, 0), (3, 2, 1), (6, 5, 4)):
        raw, rows, groups = printed_squares(copies, contradictory)
        builder = SquareRefutation(raw, rows, groups, block)
        circuit, root = builder.build()
        primary = range(24*block, 24*(block+1))
        numbers = set(primary) | {len(raw)+6*i+k for i in primary for k in range(6)}
        local = {i: rows[i] for i in numbers}
        assert len(local) == 168
        coefficients = {(r, a): (rng.randrange(prime), rng.randrange(prime))
                        for r, row in local.items() for a in legal_atoms(row)}
        for x in range(15):
            assigned = {key: (offset+x*slope) % prime
                        for key, (offset, slope) in coefficients.items()}
            outcomes.add(evaluate_certificate(circuit.nodes, root, local, assigned, prime))
            checks += 1
        counts = Counter(instruction[0] for instruction in circuit.nodes)
        conflict_leaves += counts["conflict"]
        names += len(coefficients)
        node_count += len(circuit.nodes)
    assert outcomes == {(14, 2696855312167)}
    den = 81*((8*7**3+2)*2696855312167)**2
    assert den < 2**112 and 240*den < 2**120
    return checks, names, conflict_leaves, node_count, outcomes.pop(), den


if __name__ == "__main__":
    print("Polynomial evaluations, legal names, literal conflicts, proof gates, degree/mass and denominator",
          audit())
