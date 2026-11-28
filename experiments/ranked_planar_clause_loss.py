"""Join a marked planar loss histogram to the omitted literal characters across their common span."""

from collections import Counter, defaultdict
from fractions import Fraction
from random import SystemRandom

from affine_orbit_tests_for_native_pair_merges import apply_columns, coordinate_solver, insert, parity
from affine_overlap_cuts import intersection
from affine_selector_fourier_groups import affine_space
from optimal_source_words_from_regular_leaf_pairs import fwht
from passive_packet_perfect_sample import coin
from planar_cold_clause_partition import COLD, PlanarClauseLoss
from trellis_for_affine_path_evidence import SyndromeTrellis, checked_order, profile
from trellis_for_residual_native_loss import character_checks


def exact_quotient(value, divisor):
    quotient, remainder = divmod(value, divisor)
    if remainder or quotient < 0:
        raise ArithmeticError("a projected atom count must be a nonnegative integer")
    return quotient


class RankedClauseLoss:
    """Use a supplied planar deletion. Residual pins index the sorted removed scopes."""

    def __init__(self, clauses, omit, variables=None, *, fixed=None, residual_order=None):
        self.planar = PlanarClauseLoss(clauses, variables, omit)
        self.names = self.planar.variables
        positions = {v: i for i, v in enumerate(self.names)}
        fixed = dict(fixed or {})
        if not fixed.keys() <= positions.keys() or any(bit not in (0, 1) for bit in fixed.values()):
            raise ValueError("invalid original site pin")

        def mask(scope):
            return sum(1 << positions[v] for v in scope)

        edge_index = {e: i for i, e in enumerate(self.planar.edges)}
        pivots = {}
        self.planar_basis = {}
        self.planar_edges = set()
        for scope in sorted(self.planar.terms):
            edge = scope if len(scope) == 2 else (0, scope[0])
            index = edge_index[edge]
            self.planar_edges.add(index)
            direction = mask(scope)
            if insert(pivots, direction):
                self.planar_basis[index] = direction

        self.scopes = tuple(sorted(self.planar.omitted_terms.keys() | {(v,) for v in fixed}))
        self.site_pins = {i: fixed[s[0]] for i, s in enumerate(self.scopes) if len(s) == 1 and s[0] in fixed}
        self.residual = tuple(mask(s) for s in self.scopes)
        self.weights = tuple(self.planar.omitted_terms.get(s, 0) for s in self.scopes)
        checks, independent = character_checks(self.residual)
        self.independent = tuple(independent)
        basis = [self.residual[j] for j in independent]
        self.common = intersection(self.planar_basis.values(), basis)
        self.common_rank = len(self.common)
        self.residual_rank = len(basis)
        self.recovery_bits = len(self.names)-len(self.planar_basis)-len(basis)+len(self.common)

        coordinates = coordinate_solver(basis)
        self.residual_coordinates = [coordinates(v) for v in self.residual]
        self.common_coordinates = [coordinates(v) for v in self.common]
        self.shared_columns = [0]*len(self.residual)
        for i, common_mask in enumerate(self.common_coordinates):
            for j, column in enumerate(independent):
                if common_mask >> j & 1:
                    self.shared_columns[column] |= 1 << i

        order = range(len(self.residual)) if residual_order is None else residual_order
        order = checked_order(order, len(self.residual))
        self.residual_width = max(profile(self.residual, order)[0])
        self.trellis = None
        if self.common_rank+self.residual_width < self.residual_rank:
            self.trellis = SyndromeTrellis(len(self.residual), checks, Fraction(1, 2), order=order)

    def planar_table(self, pins=None):
        """Counts indexed by common parity values and planar eighth-cost, with free lifts removed."""
        pins = dict(pins or {})
        if not pins.keys() <= self.planar_edges:
            raise ValueError("planar pins must index retained edges")
        moments = []
        for pattern in range(1 << self.common_rank):
            mask = apply_columns(self.common, pattern)
            sites = [v for j, v in enumerate(self.names) if mask >> j & 1]
            moments.append(self.planar.marked_eighths(sites, pins))
        table = [Counter() for _ in moments]
        divisor = 1 << (self.common_rank+len(self.names)-len(self.planar_basis))
        for cost in moments[0]:
            transformed = fwht([moment.get(cost, 0) for moment in moments])
            for common, value in enumerate(transformed):
                count = exact_quotient(value, divisor)
                if count:
                    table[common][cost] = count
        return table

    def residual_table(self, pins=None):
        """Count distinct residual parity words at each shared value and eighth-cost."""
        pins = dict(pins or {})
        if any(j not in range(len(self.residual)) or bit not in (0, 1) for j, bit in pins.items()):
            raise ValueError("invalid residual character pin")
        table = [Counter() for _ in range(1 << self.common_rank)]
        if any(j in pins and pins[j] != bit for j, bit in self.site_pins.items()):
            return table
        pins = self.site_pins | pins
        if self.trellis is None:
            for word in range(1 << self.residual_rank):
                if any(parity(word & self.residual_coordinates[j]) != bit for j, bit in pins.items()):
                    continue
                common = sum(parity(word & v) << j for j, v in enumerate(self.common_coordinates))
                cost = sum(w*(1-2*parity(word & v)) for w, v in zip(self.weights, self.residual_coordinates))
                table[common][cost] += 1
            return table

        layer = {(0, 0, 0): 1}
        for i, j in enumerate(self.trellis.order):
            following = defaultdict(int)
            allowed = (pins[j],) if j in pins else (0, 1)
            for (syndrome, common, cost), count in layer.items():
                for bit in allowed:
                    child = syndrome ^ (self.trellis.columns[j] if bit else 0)
                    if child not in self.trellis.backward[i+1]:
                        continue
                    shared = common ^ (self.shared_columns[j] if bit else 0)
                    following[child, shared, cost+self.weights[j]*(1-2*bit)] += count
            layer = following
        for (syndrome, common, cost), count in layer.items():
            assert syndrome == 0
            table[common][cost] += count
        return table

    def _join(self, left, right):
        histogram = Counter()
        for planar, residual in zip(left, right, strict=True):
            for a, count_a in planar.items():
                for b, count_b in residual.items():
                    cost, remainder = divmod(a+b, 8)
                    if remainder or not 0 <= cost <= self.planar.clause_count:
                        raise ArithmeticError("joined cost outside the native loss levels")
                    histogram[cost] += (count_a*count_b) << self.recovery_bits
        return dict(histogram)

    def histogram(self, planar_pins=None, residual_pins=None):
        return self._join(self.planar_table(planar_pins), self.residual_table(residual_pins))

    def partition(self, eta=COLD, *, max_loss=None, planar_pins=None, residual_pins=None):
        eta = Fraction(eta)
        if eta < 0:
            raise ValueError("a clause activity must be nonnegative")
        counts = self.histogram(planar_pins, residual_pins)
        return sum((n*eta**k for k, n in counts.items() if max_loss is None or k <= max_loss), Fraction(0))

    def draw(self, eta=COLD, rng=None, *, max_loss=None, planar_pins=None, residual_pins=None):
        """Self-reduce only on retained and residual directions, then fill the common affine fiber."""
        rng = SystemRandom() if rng is None else rng
        eta = Fraction(eta)
        if eta < 0:
            raise ValueError("a clause activity must be nonnegative")
        pinned_a, pinned_b = dict(planar_pins or {}), dict(residual_pins or {})
        left, right = self.planar_table(pinned_a), self.residual_table(pinned_b)

        def total(a, b):
            return sum((n*eta**k for k, n in self._join(a, b).items()
                        if max_loss is None or k <= max_loss), Fraction(0))

        mass = total(left, right)
        if not mass:
            raise ValueError("the requested old-word support is empty")
        equations = []
        for j, direction in self.planar_basis.items():
            if j not in pinned_a:
                one = self.planar_table(pinned_a | {j: 1})
                with_one = total(one, right)
                bit = int(coin(with_one/mass, rng))
                mass = with_one if bit else mass-with_one
                pinned_a[j] = bit
            equations.append((direction, pinned_a[j]))
        left = self.planar_table(pinned_a)
        for j in self.independent:
            if j not in pinned_b:
                one = self.residual_table(pinned_b | {j: 1})
                with_one = total(left, one)
                bit = int(coin(with_one/mass, rng))
                mass = with_one if bit else mass-with_one
                pinned_b[j] = bit
            equations.append((self.residual[j], pinned_b[j]))
        dimension, forms = affine_space(len(self.names), equations)
        if dimension != self.recovery_bits:
            raise ArithmeticError("unexpected affine lift dimension")
        seed = (rng.getrandbits(dimension) << 1) | 1
        return {v: parity(form & seed) for v, form in zip(self.names, forms)}
