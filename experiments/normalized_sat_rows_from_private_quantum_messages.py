"""Finite communication bounds and exact normalization for a measured affine register."""

from fractions import Fraction
from math import log, log1p, prod, sqrt

from transporting_one_pinned_sector_of_the_retained_sat_law import image, minimum_degree_coordinates


def endpoint_envelope(rows, dimension, visible_deficit, trim=0.5, sectors=1):
    """Bounds in nats on the translated normalized endpoint minus its true value.

    The effects have at most sectors common blocks, each of size <= dimension
    after discarding measured-identity multiplicities. The entropy is the mean
    visible hot relative entropy conditional on the actual frame.
    """
    if rows <= 0 or dimension < 1 or sectors < 1 or visible_deficit < 0 or not 0 < trim <= 0.5:
        raise ValueError("invalid matrix size, message dimensions, entropy or trim")
    spectral = log(dimension) + log(sectors)
    net = log(sectors) + 2*dimension*log1p(4*dimension/trim)
    branch = -trim*log(trim) - (1-trim)*log1p(-trim)
    lower = -spectral/(rows*log(256))
    upper = (-log1p(-trim)/(rows*log(256)) + sqrt(3840/rows) *
             (sqrt((visible_deficit+spectral+branch)/(1-trim)) + sqrt(net)))
    return lower, upper


def draw_with_known_sector_masses(masses, measure_fresh_program, rng):
    """Normalize an unknown outcome law using the known relative reference masses."""
    weights = tuple(map(Fraction, masses))
    if not weights or min(weights) <= 0:
        raise ValueError("reference sector masses must be positive")
    largest = max(weights)
    trials = 0
    while True:
        value = measure_fresh_program(rng)
        if not 0 <= value < len(weights):
            raise ValueError("the measurement returned an unknown sector")
        trials += 1
        keep = weights[value] / largest
        if rng.randrange(keep.denominator) < keep.numerator:
            return value, trials


class MeasuredAffineRows:
    """A fixed measurement emits k affine-register bits and a private uniform lift."""

    def __init__(self, records, sites, masks):
        self.records = tuple(records)
        self.sites = sites
        self.masks = tuple(masks)
        if sites < 0 or any(r < 0 or r.bit_length()>sites for r in self.masks):
            raise ValueError("observation masks must refer to the actual named sites")
        if any(r < 0 or r.bit_length()>sites or h not in (0,1) for r,h in self.records):
            raise ValueError("invalid signed Hamiltonian row")
        pivots = minimum_degree_coordinates([r for r,_ in self.records], self.masks)
        if len(pivots) != len(self.masks):
            raise ValueError("the supplied register masks must be independent")
        self.degrees = tuple(sum((r>>v)&1 for r,_ in self.records) for v in pivots)

    def acceptance_floor(self, weight):
        weight = Fraction(weight)
        if not 0 < weight <= 1:
            raise ValueError("expected a common row weight in (0,1]")
        return prod((1/(1+weight**(-deg)) for deg in self.degrees), start=Fraction(1))

    def draw(self, gibbs_word, measure_fresh_program, rng, *, max_trials=None):
        """Both callbacks draw independently at this fixed frame. Return (word, trials).

        gibbs_word draws the ordinary uniform-prior thermal word. The
        measurement callback sees neither that word nor the queried row.
        A finite cap returns None on exhaustion without manufacturing a sample.
        """
        if max_trials is not None and (not isinstance(max_trials,int) or max_trials<1):
            raise ValueError("max_trials must be a positive integer")
        trials = 0
        while max_trials is None or trials < max_trials:
            trials += 1
            word = gibbs_word(rng)
            value = measure_fresh_program(rng)
            if word < 0 or word.bit_length()>self.sites:
                raise ValueError("reference returned a word outside the named site cube")
            if value < 0 or value.bit_length()>len(self.masks):
                raise ValueError("measurement returned an outcome outside the affine register")
            if image(self.masks, word) == value:
                return word, trials
        return None
