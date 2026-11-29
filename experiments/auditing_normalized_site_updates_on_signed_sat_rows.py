"""Sample a marked site-update comparison on the full retained parity system."""

from fractions import Fraction

from included_rows_at_one_common_sat_temperature import GRID_SIZE, grid_weight
from overlapping_matching_error_patches import indices


class RetainedSiteUpdates:
    def __init__(self, records, sites):
        self.records = tuple(records)
        if sites < 1 or not self.records:
            raise ValueError("the site and row sets must both be nonempty")
        self.sites = sites
        self.incident = [[] for _ in range(sites)]
        for j, (mask, rhs) in enumerate(self.records):
            if not 0 < mask < (1 << sites) or rhs not in (0, 1):
                raise ValueError("expected signed nonempty rows on the specified sites")
            for i in indices(mask):
                self.incident[i].append(j)

    def miss(self, word, index):
        mask, rhs = self.records[index]
        return ((mask & word).bit_count() & 1) ^ rhs

    def loss_change(self, word, site):
        return sum(1 - 2*self.miss(word, j) for j in self.incident[site])

    def step(self, word, weight, rng):
        """Return the selected site and the new word under lazy Metropolis."""
        weight = Fraction(weight)
        if not 0 < weight <= 1 or not 0 <= word < 1 << self.sites:
            raise ValueError("invalid weight or site word")
        i = rng.randrange(self.sites)
        if rng.randrange(2):
            coin = weight ** max(0, self.loss_change(word, i))
            if rng.randrange(coin.denominator) < coin.numerator:
                word ^= 1 << i
        return i, word

    def cut_width(self, order):
        order = tuple(order)
        if sorted(order) != list(range(self.sites)):
            raise ValueError("the order must list each named site once")
        position = {site: j for j, site in enumerate(order)}
        difference = [0] * self.sites
        for mask, _ in self.records:
            locations = [position[i] for i in indices(mask)]
            difference[min(locations)] += 1
            difference[max(locations)] -= 1
        crossing = width = 0
        for change in difference:
            crossing += change
            width = max(width, crossing)
        return width

    def certified_steps(self, order, tolerance_bits):
        """A uniform TV horizon through weight 1/256 for this supplied order."""
        if not isinstance(tolerance_bits, int) or tolerance_bits < 1:
            raise ValueError("a positive integer precision is required")
        width = self.cut_width(order)
        degree = max(map(len, self.incident))
        return (2*self.sites**2 * 256**(2*width + degree)
                * (self.sites + 8*len(self.records) + tolerance_bits + 1))

    def orientation_trial(self, draw_candidate, horizon, rng):
        """Return a signed difference with expectation equal to the T-step drift / T."""
        if not isinstance(horizon, int) or horizon < 1:
            raise ValueError("a positive integer horizon is required")
        weight = grid_weight(rng.randrange(GRID_SIZE))
        first = draw_candidate(self.records, self.sites, weight, rng)
        _, second = self.step(first, weight, rng)
        for _ in range(rng.randrange(horizon)):
            _, first = self.step(first, weight, rng)
            _, second = self.step(second, weight, rng)
        row = rng.randrange(len(self.records))
        return self.miss(first, row) - self.miss(second, row)
