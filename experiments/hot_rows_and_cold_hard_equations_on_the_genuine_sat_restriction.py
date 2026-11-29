"""Included-row readers and exact affine conditionals on the retained signed SAT equations."""

from fractions import Fraction

from canceling_unobserved_star_components_in_activity_polynomials import indices
from decoding_short_star_syndromes_for_phase_pair_products import row_sum
from included_rows_at_one_common_sat_temperature import grid_weight
from synthesizing_pauli_clause_updates import binary_system, parity


LAST_HOT_CELL = 2666
COLD_CELL = 4095


def hot_row_probability(records, address, weight):
    """Uniform approximation on the proved hot interval for typical genuine restrictions."""
    weight = Fraction(weight)
    if not 0 <= address < len(records) or not grid_weight(LAST_HOT_CELL) <= weight <= 1:
        raise ValueError("need an included address and a weight in the certified interval")
    return weight / (1 + weight)


def cold_observation(records, reader, rng):
    """Query the supplied included-row reader at the one decision temperature."""
    if not records:
        return 0
    value = reader(records, rng.randrange(len(records)), grid_weight(COLD_CELL))
    if not 0 <= value <= 1:
        raise ValueError("the supplied reader must return a number between zero and one")
    return value


class HardEquations:
    """Uniform named sites conditional on fitting all indicated received equations."""

    def __init__(self, records, variables, selected):
        if variables < 0 or selected < 0 or selected >> len(records):
            raise ValueError("invalid site count or selected row mask")
        equations = [records[i] for i in indices(selected)]
        if any(row < 0 or row.bit_length() > variables or bit not in (0, 1)
               for row, bit in equations):
            raise ValueError("invalid signed equation")
        self.particular, self.basis = binary_system(equations, variables)
        self.variables = variables
        self.selected = selected

    def uniform_mass(self):
        """Fair named-site probability of satisfying the selected signs."""
        if self.particular is None:
            return Fraction(0)
        return Fraction(1, 1 << (self.variables - len(self.basis)))

    def miss_probability(self, record):
        if self.particular is None:
            raise ValueError("inconsistent selected equations")
        row, sign = record
        if any(parity(row & direction) for direction in self.basis):
            return Fraction(1, 2)
        return Fraction(sign ^ parity(row & self.particular))

    def draw(self, rng):
        if self.particular is None:
            raise ValueError("inconsistent selected equations")
        return self.particular ^ row_sum(self.basis, rng.getrandbits(len(self.basis)))

    def partition_term(self, count, weight):
        """Contribution of this hard set to the normalized signed site partition."""
        weight = Fraction(weight)
        if not 0 < weight <= 1 or self.selected.bit_length() > count:
            raise ValueError("invalid weight or total number of rows")
        size = self.selected.bit_count()
        return self.uniform_mass() * (1 - weight) ** size * weight ** (count - size)
