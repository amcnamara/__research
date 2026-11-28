"""Extract printed parity packets and round the remaining native clause loss."""

from collections import Counter, defaultdict
from dataclasses import dataclass
from fractions import Fraction

from affine_selector_fourier_groups import affine_space
from compressing_native_right_extension_messages import reduce_equations


@dataclass
class PacketSystem:
    variables: tuple
    equations: tuple
    covered: frozenset
    residual: tuple

    def coordinates(self):
        """Bit zero is the offset. Higher bits represent independent fair parameters."""
        solution = affine_space(len(self.variables), self.equations)
        if solution is None:
            return None
        dimension, forms = solution
        return dimension, dict(zip(self.variables, forms))


def extract_packets(clauses):
    clauses = tuple(tuple(row) for row in clauses)
    variables = tuple(sorted({abs(lit) for row in clauses for lit in row}))
    index = {v: j for j, v in enumerate(variables)}
    groups = defaultdict(lambda: defaultdict(list))
    for row_id, row in enumerate(clauses):
        ordered = sorted(row, key=abs)
        scope = tuple(abs(lit) for lit in ordered)
        if len(scope) != 3 or 0 in scope or len(set(scope)) != 3:
            raise ValueError("expected a proper ternary clause")
        corner = sum((lit < 0) << j for j, lit in enumerate(ordered))
        groups[scope][corner].append(row_id)

    equations, covered = [], set()
    for scope, corners in sorted(groups.items()):
        for forbidden in (0, 1):
            packet = [x for x in range(8) if x.bit_count() % 2 == forbidden]
            if all(x in corners for x in packet):
                equations.append((sum(1 << index[v] for v in scope), 1 ^ forbidden))
                for x in packet:
                    covered.update(corners[x])
    residual = tuple(row for i, row in enumerate(clauses) if i not in covered)
    return PacketSystem(variables, tuple(equations), frozenset(covered), residual)


def false_probability(row, forms):
    equations = [(forms[abs(lit)] >> 1, (forms[abs(lit)] & 1) ^ (lit < 0)) for lit in row]
    basis = reduce_equations(equations)
    return Fraction(0) if basis is None else Fraction(1, 1 << len(basis))


def walsh_eighths(rows, forms):
    """Integer coefficients of eight times the native loss on the affine parameters."""
    counts = Counter()
    for row in rows:
        characters = [0]
        for lit in row:
            form = forms[abs(lit)] ^ (lit < 0)
            characters += [entry ^ form for entry in characters]
        for entry in characters:
            counts[entry >> 1] += 1 - 2 * (entry & 1)
    return {mask: value for mask, value in counts.items() if value}


def restrict_character(coefficients, forms, mask, value):
    """Substitute one parity equation and remove its leading free coordinate."""
    pivot = 1 << (mask.bit_length() - 1)
    reduced = Counter()
    for direction, weight in coefficients.items():
        if direction & pivot:
            reduced[direction ^ mask] += -weight if value else weight
        else:
            reduced[direction] += weight
    substitute = (mask << 1) | value
    coordinates = {v: f ^ substitute if (f >> 1) & pivot else f for v, f in forms.items()}
    return {m: w for m, w in reduced.items() if w}, coordinates


def round_loss(system, site_order=None):
    """Minimize each conditional mean in site order or along its largest Walsh term."""
    solution = system.coordinates()
    if solution is None:
        raise ValueError("the extracted parity equations are inconsistent")
    _, forms = solution
    coefficients = walsh_eighths(system.residual, forms)
    trace = [Fraction(coefficients.get(0, 0), 8)]
    if site_order is None:
        def directions():
            while any(coefficients):
                yield max((m for m in coefficients if m), key=lambda m: (abs(coefficients[m]), -m))
    else:
        if sorted(site_order) != sorted(forms):
            raise ValueError("the supplied order must list each original site once")

        def directions():
            for v in site_order:
                if forms[v] >> 1:
                    yield forms[v] >> 1

    for mask in directions():
        value = int(coefficients.get(mask, 0) > 0)
        coefficients, forms = restrict_character(coefficients, forms, mask, value)
        trace.append(Fraction(coefficients.get(0, 0), 8))
    return {v: f & 1 for v, f in forms.items()}, trace
