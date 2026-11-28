"""Exact controls for pinned raw losses, the clipped sector coin and full weights."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from random import Random
from types import SimpleNamespace
from unittest.mock import patch

from check_padded_xor_physical_completion import fixture
from dispersed_passive_sat import DispersedPassive
from interior_selector_marginal import bridge, mul, private, trace_chain


class FirstCoin(Random):
    def __init__(self, value, scale):
        super().__init__(11299+value)
        self.first = value
        self.scale = scale

    def randrange(self, bound):
        if self.first is not None:
            first, self.first = self.first, None
            assert bound == self.scale
            return first
        return super().randrange(bound)


def physical_sectors():
    rows, _, raw, _ = fixture([(-1, -1, -1)], [], 1, 1, 779)
    model = DispersedPassive.from_clauses(rows, 2, 3, demand_step=0)
    assert len(model.names) == len(raw)+1+2*model.ring.n
    matrices = {(c, p, d): mul(private(c, p), bridge(2, d)) for c, p, d in product((0, 1), repeat=3)}
    counts = Counter()
    for values in product((0, 1), repeat=len(model.names)):
        bits = dict(zip(model.names, values))
        mass = trace_chain([matrices[any(bits[abs(v)] == (v > 0) for v in row),
                                     len(row) == 1, j == 3] for j, row in enumerate(rows)])
        weight, remainder = divmod(mass, 3**len(rows))
        assert not remainder
        selector_sum = sum(bits[v] for v in model.body.selector_ids)
        counts[bits[raw[0]], selector_sum] += weight
    draws = 0
    for bit, ties in product((0, 1), repeat=2):
        pinned = DispersedPassive.from_clauses(rows, 2, 3, {raw[0]: bit}, 0, active_ties=ties)
        sectors = [sum(mass for (b, ones), mass in counts.items()
                       if b == bit and pinned.is_active(ones) == phase) for phase in (0, 1)]
        assert sectors == pinned.enumerate_sectors()[0]
        assert pinned.weight_bounds(F(1, 8)) == (sectors[0],)*2
        scale = 1 << len(pinned.free_names)
        assert F(sectors[1], sum(sectors)) > F(1, scale)
        for first in (0, scale-1):
            bits, colors = pinned.sample_clipped(FirstCoin(first, scale))
            ones = sum(bits[v] for v in pinned.body.selector_ids)
            assert pinned.is_active(ones) == (first == 0) and bits[raw[0]] == bit
            assert len(colors) == 3*len(rows)
            draws += 1
        for method in (pinned.sample_full_on_no, lambda: pinned.weight_bounds(F(1, 8), full_on_no=True)):
            try:
                method()
            except ValueError:
                continue
            raise AssertionError("unpinned entry point accepted pins")
    return 1 << len(model.names), draws


def loss_certificates():
    old = [(1, 1, -2), (-1, 2, 2), (2, 2, 2), (2, 2, 2), (-1, -1, -1)]
    rows, clauses, raw, _ = fixture(old, [], 1, 1, 2553)
    checks = 0
    for partial in product((None, 0, 1), repeat=2):
        pins = {v: bit for v, bit in zip(raw, partial) if bit is not None}
        model = DispersedPassive.from_clauses(rows, 2, 4, pins)
        n = model.ring.n
        forced = sum(all(pins.get(abs(lit)) == (lit < 0) for lit in clause) for clause in clauses)
        j = sum(pins.values())
        cap = F(1, 1 << len(model.free_names))
        nonselector = 1 << (len(raw)+len(old)+n-len(pins))
        for exponent in (1, 5, 8, 12, 16, 24, 32, 48, 96, 350):
            # This tests the certificate inequality independently of the
            # shortened physical repetitions in this printed decoder fixture.
            penalty = F(1, 2**exponent)
            with patch.object(model.ring, "penalty", penalty):
                for v in range(len(old)+1):
                    odds = F(51, 50)**n * nonselector * penalty**(v-j)
                    assert model.certifies_active_cap(v) == (odds <= cap)
                    checks += 1
                assert model.certifies_active_cap() == model.certifies_active_cap(forced)
                checks += 1
    for v in (-1, len(clauses)+1, F(3, 2)):
        try:
            model.certifies_active_cap(v)
        except ValueError:
            continue
        raise AssertionError("invalid supplied lower bound accepted")
    # For the actual Margulis square, N <= (2 sqrt(m)+1)^2 <= 81m/16
    # once p <= 3m and m >= 16. At j <= 3 gamma m/4 the loss pays 24m bits.
    assert F(51, 50)**32 < 2
    assert 8 + (3+F(1, 32))*F(81, 16) < 24
    return checks


class FixedCoins:
    def __init__(self, outcomes):
        self.outcomes = iter(outcomes)

    def randrange(self, bound):
        value, expected = next(self.outcomes)
        assert bound == expected
        return value


def clipping_probabilities():
    paths = 0
    scale = 8
    for w in (F(0), F(1, 31), F(1, 9), F(1, 8), F(1, 7), F(1)):
        accept = min(F(1), scale*w)
        masses = (w.denominator-w.numerator, w.numerator)
        sectors = Counter()
        for first in range(scale):
            for second in range(accept.denominator):
                enumerations = []
                def enumerate_sectors(phase, rng):
                    enumerations.append(phase)
                    return masses, 1
                model = SimpleNamespace(free_names=range(3), enumerate_sectors=enumerate_sectors,
                                        color_draw=lambda bits, rng: bits, sample_passive=lambda rng: 0)
                rng = FixedCoins([(first, scale), (second, accept.denominator)])
                outcome = DispersedPassive.sample_clipped(model, rng)
                assert enumerations == ([1] if first == 0 else [])
                sectors[outcome] += F(1, scale*accept.denominator)
                paths += 1
        assert sectors[1] == min(F(1, scale), w) and sum(sectors.values()) == 1
    return paths


def count_enclosures():
    # An exactly evaluable empty gas isolates both truncation errors. Include a
    # synthetically short free inventory to test the fine-accuracy switch itself.
    cases = 0
    for n, h in ((12, 25), (24, 18), (32, 8)):
        for active in (0, 1):
            passive = (1 << h)-1
            entries = [passive, active]
            model = DispersedPassive.__new__(DispersedPassive)
            model.ring = SimpleNamespace(n=n)
            model.free_names = range(h)
            model.stage, model.reference = SimpleNamespace(scale=F(passive)), 1
            model.gas = lambda: SimpleNamespace(host={0}, bounds=lambda graph, v, width: (F(1), F(1)))
            threshold = F(8, 1 << min(n, h))
            for eps in (threshold/2, threshold, F(1, 2)):
                enumerations = []
                def enumerate_sectors():
                    enumerations.append(True)
                    return entries, None
                model.enumerate_sectors = enumerate_sectors
                lo, hi = model.full_weight_bounds_under_cap(eps)
                assert lo <= sum(entries) <= hi <= (1+eps)*lo
                assert bool(enumerations) == (eps < threshold or h <= 16)
                cases += 1
    return cases


if __name__ == "__main__":
    atoms, draws = physical_sectors()
    print(f"Checked {atoms:,} physical Boolean atoms under four pinned sector partitions "
          f"and {draws} complete clipped draws.")
    print(f"Verified {loss_certificates()} raw loss certificates, including signed repeated "
          "literals, supplied losses and the three-quarter pin margin.")
    print(f"Exhausted {clipping_probabilities()} clipping-coin paths and "
          f"{count_enclosures()} full-count enclosures.")
