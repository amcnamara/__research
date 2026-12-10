"""Eliminate measured exterior parities and draw a uniform named lift at fixed logical spins."""

from canceling_unobserved_star_components_in_activity_polynomials import fundamental
from random_column_bases_on_affine_sat import columns_of
from synthesizing_pauli_clause_updates import parity
from trellis_for_affine_path_evidence import SyndromeTrellis, profile


def impose(word, equations):
    """Each pivot is the highest bit of its equation. Preserve nonpivot values."""
    for pivot, mask, rhs in equations:
        if parity(word & mask) != rhs:
            word ^= 1 << pivot
    return word


def physical_checks(native, observations):
    """Convert XORs of actual Boolean names to canonical exterior coordinates."""
    address = {abs(native.mapping[v]): (i, 1 ^ int(native.mapping[v] < 0))
               for i, v in enumerate(native.sites)}
    checks = []
    for sites, value in observations:
        if value not in (0, 1):
            raise ValueError("a measured parity must be zero or one")
        mask = 0
        for site in sites:
            if site not in address:
                raise ValueError("the measured name is outside the received exterior")
            i, offset = address[site]
            mask ^= 1 << i
            value ^= offset
        checks.append((mask, value))
    return tuple(checks)


class NamedParityFiber:
    """An affine system on freely filled names and a residual system on the logical spins."""

    def __init__(self, native, reference, observations):
        self.reference = reference
        self.checks = physical_checks(native, observations)
        lanes, logical = {}, {}
        self.logical_size = len(reference.nodes)
        self.lane_mask = ((1 << reference.sites) - 1) ^ reference.pinned ^ sum(reference.pivots.values())
        for mask, rhs in self.checks:
            rhs ^= parity(mask & reference.fixed_word)
            named = mask & ~reference.pinned
            spins = 0
            for i, vertex in enumerate(reference.nodes):
                if named & reference.pivots[vertex]:
                    named ^= reference.bundles[vertex]
                    spins ^= 1 << i
                    rhs ^= reference.gauge[vertex]
            while named:
                top = named.bit_length() - 1
                if top not in lanes:
                    lanes[top] = named, spins, rhs
                    break
                row, extra, value = lanes[top]
                named, spins, rhs = named ^ row, spins ^ extra, rhs ^ value
            else:
                while spins:
                    top = spins.bit_length() - 1
                    if top not in logical:
                        logical[top] = spins, rhs
                        break
                    row, value = logical[top]
                    spins, rhs = spins ^ row, rhs ^ value
                else:
                    if rhs:
                        raise ValueError("the measured parities contradict the observed frame")
        self.lanes = tuple((p, *lanes[p]) for p in sorted(lanes))
        self.logical = tuple((p, *logical[p]) for p in sorted(logical))
        self.lift_count = 1 << (self.lane_mask.bit_count() - len(lanes))
        self.logical_count = 1 << (self.logical_size - len(logical))
        self.columns = tuple(columns_of([(row, rhs) for _, row, rhs in self.logical], self.logical_size))
        self.target = sum(rhs << i for i, (_, _, rhs) in enumerate(self.logical))

    def uniform_logical(self, rng):
        return impose(rng.getrandbits(self.logical_size), self.logical)

    def lift(self, spin_word, rng):
        if spin_word < 0 or spin_word.bit_length() > self.logical_size or any(
                parity(spin_word & mask) != rhs for _, mask, rhs in self.logical):
            raise ValueError("the logical word is outside the measured sector")
        ref = self.reference
        word = ref.fixed_word | (rng.getrandbits(ref.sites) & self.lane_mask)
        word = impose(word, ((pivot, mask, rhs ^ parity(spins & spin_word))
                             for pivot, mask, spins, rhs in self.lanes))
        for i, vertex in enumerate(ref.nodes):
            bit = ((spin_word >> i) & 1) ^ ref.gauge[vertex]
            if parity(word & ref.bundles[vertex]) != bit:
                word ^= ref.pivots[vertex]
        return word


class MeasuredErrorTrellis:
    """Use the original error ordering and append the measured checks before computing relations."""

    def __init__(self, records, fiber, order):
        self.ref = ref = fiber.reference
        self.m = len(records)
        free = ((1 << ref.sites) - 1) ^ ref.pinned
        constraints = tuple(records) + fiber.checks
        rows = tuple(mask & free for mask, _ in constraints)
        self.offset = sum((rhs ^ parity(mask & ref.fixed_word)) << i
                          for i, (mask, rhs) in enumerate(constraints))
        basis, relations = fundamental(rows)
        self.basis = tuple((p, *basis[p]) for p in sorted(basis))
        self.free_mask = free ^ sum(1 << p for p in basis)
        error_mask = (1 << self.m) - 1
        self.equations = tuple((r & error_mask, parity(r & self.offset)) for r in relations)
        self.order = tuple(order)
        self.width = max(profile(columns_of(self.equations, self.m), self.order)[0])

    def prepare(self, width_limit):
        w = self.ref.weight
        self.trellis = SyndromeTrellis(self.m, self.equations, w / (1+w), self.order, width_limit)

    @property
    def partition(self):
        w = self.ref.weight
        return (1 << self.free_mask.bit_count()) * (1 + w)**self.m * self.trellis.probability

    def draw(self, rng):
        target = self.offset ^ self.trellis.draw(rng)
        return self.ref.fixed_word | impose(rng.getrandbits(self.ref.sites) & self.free_mask,
                                            ((p, row, parity(combination & target))
                                             for p, row, combination in self.basis))
