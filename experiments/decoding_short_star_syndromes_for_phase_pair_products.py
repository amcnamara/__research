"""Read a bounded signed-star difference, or produce a frustrated cycle by elimination."""

from synthesizing_pauli_clause_updates import parity


def row_sum(rows, selection):
    value = 0
    while selection:
        bit = selection & -selection
        value ^= rows[bit.bit_length() - 1]
        selection ^= bit
    return value


class ShortStarReader:
    """Each augmented row begins with the 60 distinct binary exterior slots."""

    def __init__(self, rows, exterior_count):
        self.rows = tuple(rows)
        if exterior_count < 0 or any(row < 0 for row in self.rows):
            raise ValueError("nonnegative binary masks are required")
        self.exterior_mask = (1 << exterior_count) - 1
        self.scopes = [row & self.exterior_mask for row in self.rows]
        if any(scope.bit_count() != 60 for scope in self.scopes):
            raise ValueError("each named pivot must have sixty distinct exterior slots")

    def peel(self, observed, threshold=56):
        """Return the attempted row set and the exterior residual, including any noise."""
        if observed < 0 or not 31 <= threshold <= 60:
            raise ValueError("the exterior flip must strictly lower Hamming weight")
        residual = observed & self.exterior_mask
        selection = 0
        while True:
            for pivot, scope in enumerate(self.scopes):
                if (residual & scope).bit_count() >= threshold:
                    residual ^= scope
                    selection ^= 1 << pivot
                    break
            else:
                return selection, residual

    def read(self, first, second, cap):
        """Return the product sign only for a verified short augmented preimage."""
        if min(first, second, cap) < 0:
            raise ValueError("addresses and the row cap must be nonnegative")
        difference = first ^ second
        chosen, residual = self.peel(difference)
        if residual or chosen.bit_count() > cap or row_sum(self.rows, chosen) != difference:
            return None
        return (-1) ** parity(chosen)


def odd_dependency(rows):
    """An odd fundamental dependency of size at most rank+1, when it exists."""
    basis = {}
    for i, row in enumerate(rows):
        representation = 1 << i
        while row:
            lead = row.bit_length() - 1
            if lead not in basis:
                basis[lead] = row, representation
                break
            prior, support = basis[lead]
            row ^= prior
            representation ^= support
        if not row and parity(representation):
            return representation
    return None


def stress_walk(rows, dependency, cap):
    """Consecutive differences partition a supplied odd dependency into short sets."""
    if cap < 1 or not parity(dependency) or row_sum(rows, dependency):
        raise ValueError("a positive cap and an odd dependency are required")
    vertices = [0]
    while dependency:
        block = 0
        for _ in range(min(cap, dependency.bit_count())):
            bit = dependency & -dependency
            block |= bit
            dependency ^= bit
        vertices.append(vertices[-1] ^ row_sum(rows, block))
    return vertices
