"""Encode each failed matrix transversal as exactly one unavoidable ternary loss."""

from itertools import product
from operator import and_, or_


def gate_clauses(left, right, output, operation):
    """Forbid the four truth-table entries whose output is incorrect."""
    for x, y in product((0, 1), repeat=2):
        yield (
            -left if x else left,
            -right if y else right,
            output if operation(x, y) else -output,
        )


class TransversalSource:
    """Cell names come first. Each check has private constants and gate outputs."""

    def __init__(self, side, checks):
        self.side = side
        self.checks = tuple(tuple(check) for check in checks)
        if side < 2 or not self.checks:
            raise ValueError("a square of side at least two and a nonempty check family are required")
        self.rows = []
        self.scopes = []
        self.name_count = side * side
        for perm in self.checks:
            if len(perm) != side or set(perm) != set(range(side)):
                raise ValueError("a transversal must be a permutation")
            cells = tuple(1 + side * i + j for i, j in enumerate(perm))
            self.scopes.append(cells)
            first = self.name_count + 1
            seen, twice = first, first + 1
            self.name_count += 3
            for bits in product((0, 1), repeat=3):
                if any(bits):
                    self.rows.append(tuple(-(first + i) if bit else first + i
                                           for i, bit in enumerate(bits)))
            for cell in cells:
                new_seen, collision, new_twice = range(self.name_count + 1, self.name_count + 4)
                self.rows.extend(gate_clauses(seen, cell, new_seen, or_))
                self.rows.extend(gate_clauses(seen, cell, collision, and_))
                self.rows.extend(gate_clauses(twice, collision, new_twice, or_))
                seen, twice = new_seen, new_twice
                self.name_count += 3
            self.rows.extend(((seen, first, first + 1), (-twice, first, first + 1)))

    def complete(self, cells):
        """Fill the named auxiliary bits from a bit mask in row-major order."""
        if not 0 <= cells < 1 << (self.side ** 2):
            raise ValueError("matrix outside the printed square")
        word = cells
        used = self.side ** 2
        for scope in self.scopes:
            seen = twice = 0
            used += 3
            for name in scope:
                bit = (cells >> (name - 1)) & 1
                collision = seen & bit
                seen |= bit
                twice |= collision
                word |= (seen + 2 * collision + 4 * twice) << used
                used += 3
        return word
