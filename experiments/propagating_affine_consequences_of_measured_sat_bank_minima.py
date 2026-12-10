"""Propagate the affine consequences of the cheapest attained tuples at each numbered pivot."""

from dataclasses import dataclass

from canceling_unobserved_star_components_in_activity_polynomials import indices
from coupled_lane_choices_on_measured_planar_sat_words import star_requirements
from joining_cyclic_planar_sat_piece_interfaces import NumberedCyclicSAT
from parity_restricted_cuts_on_measured_planar_sat_words import exterior_functionals
from repairing_measured_named_planar_sat_words import MeasuredNativeRepair
from signed_thermal_fibers_of_disjoint_star_dependencies import reduce_row


def add_equation(basis, form, rhs):
    residual, offset = reduce_row(form, basis)
    rhs ^= offset
    if residual:
        basis[residual.bit_length()-1] = residual, rhs
        return True
    return not rhs


def xor_selected(words, mask):
    result = 0
    for j in indices(mask):
        result ^= words[j]
    return result


@dataclass(frozen=True)
class LocalMinimum:
    forms: tuple
    masks: tuple
    cost: int

    def compatible(self, basis, mask):
        extended = basis.copy()
        return all(add_equation(extended, form, (mask >> j) & 1) for j, form in enumerate(self.forms))

    def projection_size(self, basis):
        extended = basis.copy()
        for form in self.forms:
            residual, _ = reduce_row(form, extended)
            if residual:
                extended[residual.bit_length()-1] = residual, 0
        return 1 << (len(extended)-len(basis))


def local_minimum(banks, max_rank):
    basis, forms, coordinates = {}, [], {}
    for bank in banks:
        for pair in bank:
            for form, _ in pair:
                if form in coordinates:
                    continue
                residual, expression = reduce_row(form, basis)
                if residual:
                    if len(forms) >= max_rank:
                        raise ValueError("a local bank projection exceeds the requested rank limit")
                    bit = 1 << len(forms)
                    forms.append(form)
                    basis[residual.bit_length()-1] = residual, expression ^ bit
                    expression = bit
                coordinates[form] = expression
    tables = []
    for word in range(1 << len(forms)):
        tables.append(min(sum(all((coordinates[form] & word).bit_count() % 2 == bit for form, bit in pair)
                              for pair in bank) for bank in banks))
    least = min(tables)
    return LocalMinimum(tuple(forms), tuple(i for i, cost in enumerate(tables) if cost == least), least)


class MeasuredBankMinima:
    def __init__(self, repair, *, max_rank=8):
        if max_rank < 0:
            raise ValueError("local projection rank limit must be nonnegative")
        self.repair = repair
        self.base = repair.repair().word
        self.forms = exterior_functionals(repair)
        self.floor = 0
        self.tables = []
        self.locations = []
        for kind, groups, ends, weight in repair.prices.tables:
            minimum = local_minimum(star_requirements(ends, self.base, self.forms), max_rank)
            self.floor += weight*minimum.cost
            if len(minimum.masks) < (1 << len(minimum.forms)):
                self.tables.append(minimum)
                self.locations.append((kind, groups))
        self.rounds = []
        self.status = "unstarted"

    def complete(self):
        basis = {}
        self.rounds = []
        while True:
            forced = []
            changed_tables = []
            resolved = True
            for i, table in enumerate(self.tables):
                live = [x for x in table.masks if table.compatible(basis, x)]
                if not live:
                    self.status = "incompatible local minima"
                    return None
                if len(live) == table.projection_size(basis):
                    continue
                resolved = False
                progress = False
                for h in range(1, 1 << len(table.forms)):
                    rhs = (h & live[0]).bit_count() % 2
                    if all((h & x).bit_count() % 2 == rhs for x in live[1:]):
                        form = xor_selected(table.forms, h)
                        if reduce_row(form, basis)[0]:
                            forced.append((form, rhs))
                            progress = True
                if progress:
                    changed_tables.append(i)
            if resolved:
                break
            if not forced:
                self.status = "ambiguous at the affine fixed point"
                return None
            for form, rhs in forced:
                if not add_equation(basis, form, rhs):
                    self.status = "incompatible local minima"
                    return None
            self.rounds.append(tuple(changed_tables))
        parameter = 0
        for j, (form, rhs) in sorted(basis.items()):
            parameter |= (rhs ^ ((form & parameter).bit_count() % 2)) << j
        exterior = self.base ^ sum((((parameter & form).bit_count() % 2) << v) for v, form in self.forms.items())
        cost, word = self.repair.reader.native.complete(exterior)
        if cost != self.floor:
            raise ArithmeticError("the propagated word missed the sum of the local floors")
        self.status = "joint minimum attained"
        return cost, word


def received_propagated_word(printed, pins, observations, *, max_rank=8):
    reader = NumberedCyclicSAT(printed)
    repair = MeasuredNativeRepair(reader, pins, observations)
    return MeasuredBankMinima(repair, max_rank=max_rank).complete()
