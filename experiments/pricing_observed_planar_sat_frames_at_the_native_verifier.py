"""Conditional native costs from signed banks and the actual fixed exterior bits."""

from collections import Counter, defaultdict
from dataclasses import dataclass
from fractions import Fraction
from functools import cache
from math import comb

from canceling_unobserved_star_components_in_activity_polynomials import indices
from planar_ordinary_sat_reference_with_separated_pinned_components import BufferedBundleWords
from repairing_named_parity_fibers_at_the_original_sat_verifier import align_pure_bundles


def independent_price(left, right, denominator):
    """Expected minimum of independent Bin(left,1/d) and Bin(right,1/d)."""
    def tails(n):
        weights = [comb(n, j)*(denominator-1)**(n-j) for j in range(n+1)]
        return [sum(weights[k:]) for k in range(1, n+1)]
    return Fraction(sum(a*b for a, b in zip(tails(left), tails(right))),
                    denominator**(left+right))


MU = independent_price(15, 15, 4)
PAIR_CHARACTER = Fraction(comb(28, 14), 4**30)
ONE_CHARACTER = Fraction(comb(28, 14), 2**30)
FLOOR = MU - PAIR_CHARACTER
CUTOFF = Fraction(45, 16)


@cache
def pinned_price(a, b, sign):
    if not (0 <= a <= 15 and 0 <= b <= 15 and sign in (-1, 1)):
        raise ValueError("invalid signed bank or parity")
    base = independent_price(a, b, 2)
    return base + sign*ONE_CHARACTER if a == b == 15 else base


@dataclass(frozen=True)
class FramePrices:
    # The three coordinates are free/free, mixed and pinned/pinned, respectively.
    actual: tuple
    conditional: tuple
    lower: tuple
    upper: tuple


class ObservedFramePrices:
    """The signed literals use one-based received canonical coordinates."""

    def __init__(self, bundles, pinned, banks):
        self.bundles = tuple(bundles)
        self.pinned = pinned
        self.site_group = {}
        for group, mask in enumerate(self.bundles):
            if mask.bit_count() != 30 or (pinned & mask) not in (0, mask):
                raise ValueError("needed complete fixed or free 30-site bundles")
            for site in indices(mask):
                if site in self.site_group:
                    raise ValueError("overlapping bundles")
                self.site_group[site] = group
        self.tables = []
        self.literal_signs = defaultdict(set)
        self.multiplicities = [0, 0, 0]
        for sides, weight in banks.items():
            if len(sides) != 2 or any(len(side) != 15 for side in sides) or weight < 1:
                raise ValueError("expected two banks of fifteen pairs and positive multiplicity")
            signed = []
            rosters = set()
            for side in sides:
                for a, b in side:
                    pair = [(self.site_group[abs(t)-1], abs(t)-1, int(t < 0)) for t in (a, b)]
                    pair.sort()
                    rosters.add((pair[0][0], pair[1][0]))
                    signed.append(pair)
            if len(rosters) != 1 or len({site for pair in signed for _, site, _ in pair}) != 60:
                raise ValueError("each star must match two different complete bundles")
            groups, = rosters
            if groups[0] == groups[1]:
                raise ValueError("both endpoints have the same group")
            # Put a free side first at mixed stars. The signs and bank order travel with it.
            fixed = [bool(self.bundles[g] & pinned) for g in groups]
            if fixed == [True, False]:
                for pair in signed:
                    pair.reverse()
                groups = tuple(reversed(groups))
            ends = []
            for j in range(2):
                coordinates = tuple((p[j][1], p[j][2]) for p in signed)
                for site, sign in coordinates:
                    self.literal_signs[site].add(sign)
                ends.append(coordinates)
            kind = sum(fixed)
            self.multiplicities[kind] += weight
            self.tables.append((kind, groups, tuple(ends), weight))

    @classmethod
    def received(cls, receiver):
        native = receiver.native
        groups = BufferedBundleWords(receiver.fibers, 0, 1).bundles
        pos = {v: j for j, v in enumerate(native.sites, 1)}
        by_pivot = defaultdict(lambda: ([], []))
        for p, a, b in native.checks.model.rows:
            row = tuple(pos[abs(x)] if x > 0 else -pos[-x] for x in (a, b))
            by_pivot[abs(p)][int(p < 0)].append(row)
        banks = Counter(tuple(tuple(side) for side in by_pivot[p]) for p in native.checks.pivots)
        return cls(groups, receiver.fibers.pinned, banks)

    def section(self, word, *, adjust_pins=False):
        """Align free names, or (for a frame-law control) align only the pinned names."""
        selected = (mask for mask in self.bundles if bool(mask & self.pinned) == adjust_pins)
        out = align_pure_bundles(word, selected, self.literal_signs)
        if out is None:
            raise ValueError("a bundle needs more than one parity correction")
        return out

    def prices(self, word):
        actual = [0, 0, 0]
        means = [0, 0, 0]
        lower = [0, 0, 0]
        upper = [0, 0, 0]
        half = (1 << 15)-1
        for kind, _, ends, weight in self.tables:
            false = [sum((((word >> site) & 1) ^ sign) << j
                         for j, (site, sign) in enumerate(end)) for end in ends]
            both = false[0] & false[1]
            observed = min((both & half).bit_count(), (both >> 15).bit_count())
            signs = [(-1)**(bits.bit_count() % 2) for bits in false]
            if kind == 0:
                sx, sy = signs
                mean = MU + (sx + sy + sx*sy)*PAIR_CHARACTER
                low, high = FLOOR, MU+3*PAIR_CHARACTER
            elif kind == 1:
                a, b = (false[1] & half).bit_count(), (false[1] >> 15).bit_count()
                mean = pinned_price(a, b, signs[0])
                low, high = pinned_price(a, b, -1), pinned_price(a, b, 1)
            else:
                low = mean = high = observed
            actual[kind] += weight*observed
            means[kind] += weight*mean
            lower[kind] += weight*low
            upper[kind] += weight*high
        return FramePrices(tuple(actual), tuple(means), tuple(lower), tuple(upper))

    def extreme_parity_words(self, frame):
        """Attain both conditional-mean extrema for the registered signed incidence."""
        corners = {}
        degrees = Counter()
        exceptional = Counter()
        demands = defaultdict(set)
        for kind, groups, ends, weight in self.tables:
            if kind == 0:
                for group, end in zip(groups, ends, strict=True):
                    corner = sum(sign for _, sign in end) % 2
                    if corner != corners.setdefault(group, corner):
                        raise ValueError("ordinary edges have incompatible endpoint gauges")
                    degrees[group] += weight
            if kind == 1 and all(((frame >> site) & 1) != sign for site, sign in ends[1]):
                group = groups[0]
                exceptional[group] += weight
                demands[group].add(sum(sign for _, sign in ends[0]) % 2)
        low = high = frame
        for group, mask in enumerate(self.bundles):
            if mask & self.pinned:
                continue
            if group not in corners:
                raise ValueError("missing ordinary endpoint gauge")
            corner = corners[group]
            if exceptional[group]:
                if demands[group] != {1-corner}:
                    raise ValueError("exceptional clipped contacts have incompatible gauges")
                if 2*ONE_CHARACTER*exceptional[group] < 4*PAIR_CHARACTER*degrees[group]:
                    raise ValueError("exceptional unary price does not cover incident edges")
            # The minimum uses the ordinary all-false parity only at exceptional sites.
            need_low = corner if exceptional[group] else 1-corner
            if (frame & mask).bit_count() % 2 != need_low:
                low ^= mask & -mask
            else:
                high ^= mask & -mask
        return low, high
