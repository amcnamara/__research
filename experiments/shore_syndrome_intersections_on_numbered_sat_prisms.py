"""Exact thermal draws after restricting measured columns to real three-way shore fillings."""

from collections import defaultdict
from fractions import Fraction

from canceling_unobserved_star_components_in_activity_polynomials import fundamental
from conditioned_cyclic_planar_sat_spin_words import (
    ConditionalCyclicReference, assignment_syndrome, edge_options,
)
from disjoint_name_pairs_at_the_original_planar_sat_floor import saturated_component_checks
from joining_cyclic_planar_sat_piece_interfaces import NumberedCyclicSAT
from named_parities_on_observed_planar_sat_fibers import NamedParityFiber, physical_checks
from random_column_bases_on_affine_sat import columns_of
from trellis_for_affine_path_evidence import profile
from two_unmeasured_sat_names_in_a_parsimonious_prism import ComparedGroundFillings


def block_profile(directions, order):
    """A cut is inspected only at a boundary between whole edge alphabets."""
    columns = []
    boundaries = [0]
    for edge in order:
        columns.extend(directions[edge])
        boundaries.append(len(columns))
    widths, can_finish = profile(columns, range(len(columns)))
    return [widths[i] for i in boundaries], boundaries, can_finish


def kernel_order(directions):
    """Group edges whose direction variables see the same subspace of the binary kernel."""
    columns = [v for block in directions for v in block]
    _, dependencies = fundamental(columns)
    signatures = iter(columns_of(((row, 0) for row in dependencies), len(columns)))
    groups = defaultdict(list)
    for edge, block in enumerate(directions):
        space = {0}
        for _ in block:
            column = next(signatures)
            space.update([v ^ column for v in space])
        groups[frozenset(space)].append(edge)
    excess = sum(len(key).bit_length() - 1 for key in groups) - len(dependencies)
    return tuple(edge for group in groups.values() for edge in group), excess


class ShoreAlphabet:
    """Read only actual three-way ground fillings and their observed labels."""

    def __init__(self, law, old, fiber):
        self.old = old
        self.n = law.n
        self.fills = []
        self.labels = []
        directions = []
        self.target = fiber.target ^ assignment_syndrome(fiber.columns, old)
        for edge, (u, v) in enumerate(law.ends):
            choices = edge_options(0, old >> u & 1, old >> v & 1, (0,) * 12)[1][0]
            if len(choices) != 3:
                raise ValueError("expected opposite endpoints and three unchanged minimum fillings")
            start = self.n + 12 * edge
            columns = fiber.columns[start:start+12]
            labels = [assignment_syndrome(columns, x) for x in choices]
            self.target ^= labels[0]
            differences = tuple(v ^ labels[0] for v in labels)
            self.fills.append(choices)
            self.labels.append(differences)
            directions.append(tuple(dict.fromkeys(v for v in differences if v)))
        self.directions = directions

    def draw(self, rng):
        return self.unrank(rng.randrange(self.count))


class ShoreTrellis(ShoreAlphabet):
    """Count and uniformly unrank original minimum fillings of one old shore."""

    def __init__(self, law, old, fiber, limit, order=None):
        super().__init__(law, old, fiber)
        directions = self.directions

        grouped, self.excess = kernel_order(directions)
        if order is None:
            natural = tuple(range(len(directions)))
            order = min((grouped, natural), key=lambda p: max(block_profile(directions, p)[0]))
        if sorted(order) != list(range(len(directions))):
            raise ValueError("the input order must cover every old edge exactly once")
        self.order = tuple(order)
        widths, ends, can_finish = block_profile(directions, self.order)
        self.width = max(widths)
        self.prefix = [{0: 1}]
        if not can_finish(self.target, 0):
            self.count = 0
            return
        if self.width > limit:
            raise ValueError("the measured shore exceeds the requested syndrome width")
        for j, edge in enumerate(self.order, 1):
            updated = defaultdict(int)
            for key, count in self.prefix[-1].items():
                for value in self.labels[edge]:
                    result = key ^ value
                    if can_finish(result ^ self.target, ends[j]):
                        updated[result] += count
            if len(updated) > 1 << widths[j]:
                raise ArithmeticError("more reachable labels than the measured intersection permits")
            self.prefix.append(dict(updated))
        self.count = self.prefix[-1].get(self.target, 0)

    def unrank(self, index):
        if not 0 <= index < self.count:
            raise ValueError("requested ground word outside this shore")
        key, word = self.target, self.old
        for j in reversed(range(len(self.order))):
            edge = self.order[j]
            for value, fill in zip(self.labels[edge], self.fills[edge], strict=True):
                ways = self.prefix[j].get(key ^ value, 0)
                if index < ways:
                    word |= fill << (self.n + 12 * edge)
                    key ^= value
                    break
                index -= ways
            else:
                raise ArithmeticError("missing reachable prefix during unranking")
        if key or index:
            raise ArithmeticError("nonzero residual after shore unranking")
        return word


class ShoreCounts(ComparedGroundFillings):
    shore_type = ShoreTrellis

    def __init__(self, law, fiber, limit, orders=None):
        if law.field or law.uncut:
            raise ValueError("expected the two homogeneous bipartite shores")
        self.target, self.floor = fiber.target, law.floor
        olds = (law.shore, law.shore ^ ((1 << law.n) - 1))
        if orders is None:
            orders = (None, None)
        self.shores = [self.shore_type(law, old, fiber, limit, order)
                       for old, order in zip(olds, orders, strict=True)]
        self.weights = [shore.count for shore in self.shores]
        self.count = sum(self.weights)


class MeasuredShoreReference(ConditionalCyclicReference):
    """General affine observations. Require at least one unchanged ground word."""

    counter = ShoreCounts

    def __init__(self, reader, pins, observations, *, weight=None, width_limit=None):
        self.native = reader.native
        self.observations = tuple(observations)
        self.limit = width_limit
        super().__init__(reader, pins, self.observations, weight=weight)
        if self.minima is None:
            self.minima = self.make_minima()
        if not 0 < self.law.q < 1:
            raise ValueError("the penalty ratio must lie strictly between zero and one")

    def make_minima(self):
        if self.limit is None:
            self.limit = self.law.N.bit_length()
        if type(self.limit) is not int or self.limit < 0:
            raise ValueError("the syndrome width budget must be a nonnegative integer")
        minima = self.counter(self.law, self.fiber, self.limit)
        if not minima.count:
            raise ValueError("the measurements exclude both original ground shores")
        return minima

    def _checked_tap(self, query):
        if len(query) != 2 or query[0] == query[1]:
            raise ValueError("two different exterior names are required")
        if any(len(pair) != 2 for pair, _ in self.observations):
            raise ValueError("expected a matching of observed physical names")
        augmented = self.observations + ((tuple(query), 1),)
        saturated_component_checks(self.native, self.ref, augmented)
        return augmented

    def measured_pair(self, query):
        """Verify the disjoint-pair promise and price a new pair on the original orders."""
        augmented = self._checked_tap(query)
        tapped = NamedParityFiber(self.native, self.ref, augmented)
        orders = tuple(shore.order for shore in self.minima.shores)
        high = self.counter(self.law, tapped, self.limit+1, orders)
        high_mass = tapped.lift_count * high.count
        all_mass = self.fiber.lift_count * self.g
        probability = Fraction(high_mass, all_mass)
        bound = self.fiber.logical_count * self.law.q
        # A common unknown tail of mass at most 'bound' in logical ground units.
        lower = probability * self.g / (self.g + bound)
        upper = (probability * self.g + bound) / (self.g + bound)
        return probability, (lower, upper)

    def draw_pair(self, query, rng):
        """Sample the true thermal two-name law by restricting the uniform named lift."""
        self._checked_tap(query)
        masks = physical_checks(self.native, [((name,), 0) for name in query])
        word = self.draw(rng)
        return tuple((mask & word).bit_count() % 2 ^ offset for mask, offset in masks)


def sample_two_names(printed, pins, observations, query, rng, *, width_limit=None):
    reader = NumberedCyclicSAT(printed)
    model = MeasuredShoreReference(reader, pins, observations, width_limit=width_limit)
    if model.fiber.logical_count * model.law.q > model.g:
        raise ValueError("this temperature lacks the certified two-trial bound")
    return model.draw_pair(query, rng)
