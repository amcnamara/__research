"""Sample or count the original physical law from a defect envelope on each nearest-center domain."""

from fractions import Fraction as F
from functools import lru_cache
from math import prod

from affine_physical_xor_path import local_interval
from exact_padded_old_transfer import odds_coin
from physical_bias_on_sparse_matching_chains import prepare_physical_draw
from physical_cycles_with_dominant_rails import RailEnvelope


class NearestCycleCenters:
    """Bounds are relative to each original pole and apply only to words assigned to that pole."""
    def __init__(self, reference, roots, pins=None):
        roots = tuple(map(F, roots))
        if not roots:
            raise ValueError("two distinct complementary centers require at least one cycle")
        self.full = (1 << len(roots))-1
        self.poles = (reference, reference ^ self.full)
        self.charts = {}
        self.forced = {}
        for pole in self.poles:
            chart = RailEnvelope(pole, roots, pins)
            if self.owner(chart.anchor) == pole:
                self.charts[pole] = chart
                self.forced[pole] = prod(r*r for j, r in enumerate(roots) if (chart.anchor ^ pole) >> j & 1)
        if not self.charts:
            raise ValueError("no feasible nearest-center domain")

    def owner(self, word):
        d = (word ^ self.poles[0]).bit_count()
        return self.poles[int(2*d > self.full.bit_count())]

    def prepare_label_sampler(self, selector):
        choices = tuple((p, chart.mass*self.forced[p]) for p, chart in self.charts.items())
        if len(choices) == 1:
            def which(rng):
                return choices[0][0]
        else:
            which = selector(choices)

        @lru_cache(maxsize=16)
        def race(word, pole, bound):
            return selector(((word, 1), (pole, 4*bound)))

        def draw(rng):
            while True:
                p = which(rng)
                word, r = self.charts[p].proposal(rng)
                if self.owner(word) != p:
                    continue
                if word == p:
                    if rng.randrange(4) == 0:
                        return word
                elif odds_coin(lambda: race(word, p, r*self.forced[p])(rng) == word, rng):
                    return word
        return draw

    def count_interval(self, epsilon, interval):
        epsilon = F(epsilon)
        if not 0 < epsilon <= 1:
            raise ValueError("relative tolerance must lie in (0,1]")
        eta = epsilon/4
        lo = hi = 0
        for p, chart in self.charts.items():
            surcharge = F(1)
            if p != chart.anchor:
                _, pole_hi = interval(p, F(1, 4))
                first_lo, _ = interval(chart.anchor, F(1, 4))
                surcharge = max(F(1), F(pole_hi*self.forced[p], first_lo))
            for word in chart.heavy_labels(eta/(chart.root_mass*surcharge)):
                if self.owner(word) == p:
                    lower, upper = interval(word, eta)
                    lo += lower
                    hi += upper
        return lo, (1+eta)*hi


class TwoCenterPhysicalPath:
    def __init__(self, path, reference, roots, parity_pins=None):
        roots = tuple(roots)
        if len(roots) != len(path.generators):
            raise ValueError("supply a root bound for each recovered cycle")
        self.path = path
        pins = path.cycle_pins({} if parity_pins is None else parity_pins)
        if pins is None:
            raise ValueError("inconsistent individual path parities")
        self.law = NearestCycleCenters(reference, roots, pins)
        self.fixed = lru_cache(maxsize=12)(lambda word: path.fixed(path.raw_word(word)))

    def prepare_sampler(self):
        return prepare_physical_draw(self.law, self.fixed, self.path.local.body)

    def count_interval(self, epsilon):
        return self.law.count_interval(epsilon, lambda word, eps: local_interval(self.fixed(word), eps))
