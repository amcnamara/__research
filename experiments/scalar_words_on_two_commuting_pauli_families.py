"""Construct a word realizing all scalar relations of named ternary Pauli clauses."""

from itertools import combinations

from forest_phase_characters import echelon
from rounding_named_pauli_clause_measurements import multiply, symplectic


def scalar_word(clauses, width, operators):
    """Return a compatible word, or None if the scalar equations contradict.

    The supplied measurements must commute on each proper clause and give the
    forbidden bit pattern zero probability on every state.
    """
    directions = sorted({p for p, _ in operators.values()} - {0})
    coordinate = {p: 1 << i for i, p in enumerate(directions)}
    coordinate[0] = 0
    equations = set()
    for clause in clauses:
        if len(clause) != 3 or len({abs(v) for v in clause}) != 3:
            raise ValueError("a proper ternary clause is required")
        axes = [operators[abs(v)][0] for v in clause]
        if any(symplectic(p, q, width) for p, q in combinations(axes, 2)):
            raise ValueError("clause measurements do not commute")
        forbidden = [(v < 0) ^ operators[abs(v)][1] for v in clause]
        excluded = False
        for subset in range(1, 8):
            direction = phase = mask = bit = 0
            for i, p in enumerate(axes):
                if subset >> i & 1:
                    phase += multiply(direction, p, width)
                    direction ^= p
                    mask ^= coordinate[p]
                    bit ^= forbidden[i]
            if direction == 0:
                rhs = (phase // 2) % 2
                equations.add((mask, rhs))
                excluded |= bit != rhs
        if not excluded:
            raise ValueError("the forbidden corner has a nonzero joint projector")
    rows = echelon(equations)
    if rows is None:
        return None
    seed = 0
    for i, (row, rhs) in sorted(rows.items()):
        if (row & seed).bit_count() % 2 != rhs:
            seed |= 1 << i
    return {name: int(bool(coordinate[p] & seed)) ^ sign
            for name, (p, sign) in operators.items()}
