"""Finite-temperature site moments and adaptive local reads on expanding signed 60-XOR prefixes."""

from fractions import Fraction

from decoding_short_star_syndromes_for_phase_pair_products import ShortStarReader
from local_parity_laws_for_many_clause_responders import affine_sample


class LocalGibbsPrefix:
    """The supplied expansion size certifies >55k private sites on every k-row set up to it."""

    def __init__(self, rows, target, site_count, expansion_size, weight=Fraction(1, 256)):
        self.rows = tuple(rows)
        self.reader = ShortStarReader(self.rows, site_count)
        if any(row.bit_length() > site_count for row in self.rows):
            raise ValueError("a row uses an unnamed exterior site")
        if not 0 <= target < 1 << len(self.rows) or expansion_size < 1:
            raise ValueError("invalid signing or expansion size")
        self.weight = Fraction(weight)
        if self.weight <= 0:
            raise ValueError("the row weight must be positive")
        self.site_count = site_count
        self.target = target
        self.expansion_size = expansion_size
        self.max_sites = min(site_count, 24 * expansion_size)

    def _check_sites(self, sites):
        if sites < 0 or sites.bit_length() > self.site_count:
            raise ValueError("site mask outside the named prefix")
        if sites.bit_count() > self.max_sites:
            raise ValueError("the requested sites exceed the certified local degree")

    def moment(self, sites):
        """Evaluate a single entry without enumerating site words or row masks."""
        self._check_sites(sites)
        selected, residual = self.reader.peel(sites)
        if residual or selected.bit_count() > self.expansion_size // 2:
            return Fraction(0)
        sign = (-1) ** ((selected & self.target).bit_count() % 2)
        return sign * ((1 - self.weight) / (1 + self.weight)) ** selected.bit_count()

    def closing_rows(self, sites):
        """Collect rows with at most four names still outside the growing site set."""
        self._check_sites(sites)
        included = set()
        while True:
            old_size = len(included)
            for index, row in enumerate(self.rows):
                if index not in included and (row & sites).bit_count() >= 56:
                    included.add(index)
                    sites |= row
            if len(included) > self.expansion_size // 2:
                raise ValueError("the prefix violates the supplied expansion bound")
            if len(included) == old_size:
                return sorted(included)

    def start_draw(self, rng):
        """Start one local transcript, retaining the same private row errors at every read."""
        noisy = self.target
        numerator = self.weight.numerator
        denominator = numerator + self.weight.denominator
        for index in range(len(self.rows)):
            if rng.randrange(denominator) < numerator:
                noisy ^= 1 << index
        return LocalGibbsDraw(self, noisy, rng)


class LocalGibbsDraw:
    def __init__(self, prefix, noisy, rng):
        self.prefix = prefix
        self.noisy = noisy
        self.rng = rng
        self.seen = 0
        self.word = 0

    def read(self, sites):
        """Return the bits in the requested mask at their original site positions."""
        window = self.seen | sites
        selected = self.prefix.closing_rows(window)
        if sites & ~self.seen:
            equations = []
            extended = window
            for j in selected:
                row = self.prefix.rows[j]
                extended |= row
                equations.append((row, (self.noisy >> j) & 1))
            pins = self.seen
            while pins:
                bit = pins & -pins
                equations.append((bit, int(bool(self.word & bit))))
                pins ^= bit
            sample = affine_sample(extended, equations, self.rng)
            self.seen = window
            self.word = sample & window
        return self.word & sites
