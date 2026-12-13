"""Reconstruct the rare retry law and price one cached voter batch on the same input."""
import sys
from fractions import Fraction as F
from math import comb
from types import SimpleNamespace

import numpy as np

from noisy_survival_at_the_merged_prism_marker import NoisyPair, NUM, ShiftedFloor
from check_an_empty_activated_sector_under_noisy_prism_decisions import named, CheckBundles, gap_one
from check_original_vertices_after_uniform_planar_sat_buffer_sampling import INTERNAL


def law(truth):
    # Scaled one-layer arithmetic control; no real frame is assumed.
    n = 2
    a = 27
    f = 7
    h = 13
    W = int(truth)
    reserve = F(1, 1 << h)
    q = F(524643, 1 << 27)
    p = 1 / (1 + W + reserve)
    x = 1 / (2 - W + reserve)
    d = 2 * n + 2 + h
    beta = F(1, 1 << n)
    raw = F(1, 4) if truth else F(1, 3)
    rho = sum(comb(29, k) * raw**k * (1 - raw)**(29 - k) for k in range(15, 30))
    u = V = 0
    for k in range(d + int(not truth), 2 * d + 1):
        # k erroneous positions, strict greater gives false at a tie.
        s = comb(2 * d, k) * (1 - rho)**(2 * d - k)
        u += s * rho**k
        V += s * (8 * rho)**d * rho**(k - d) / 4**d
    assert V == (1 << d) * u
    # A ticket with a wrong-guess draw X either adds one eligible label
    # at scale 2^(-n-2), or debits W and one fraction of a further label.
    yes = p * (1 - reserve * (W + reserve) / (1 << (n + 2)))
    no = p + p * reserve / (1 << (n + 2))
    rare = (1 - (1 - beta) * V) * p + (1 - beta) * V * (x * yes + (1 - x) * no)
    correct = (1 - beta) * p + beta * rare
    incorrect = (1 - beta) * x + beta * rare
    # Remaining logical seeds have varying positive gaps. The first is charged.
    seeds = [(1, 1)] + [(i % 2, 1 + i % 3) for i in range((1 << f) - a * (1 + W) - 1)]
    hot = [F(0), F(0)]
    for i, (b, g) in enumerate(seeds):
        debit = F(a, 32) * F(1 << 19, 524643) if i == 0 else 0
        hot[b] += F(524643, 1 << 20) * q**(g - 1) * (1 - debit) / (1 << f)
    target = (a * W + sum(q**g for b, g in seeds if b)) / \
        (a * (1 + W) + sum(q**g for b, g in seeds))

    def retry(z):
        x = a * z + z * hot[0]
        y = a * (1 - z) + z * hot[1]
        return y / (x + y)
    fresh = retry((1 - u) * correct + u * incorrect)
    cached = (1 - u) * retry(correct) + u * retry(incorrect)
    assert fresh == target and cached > fresh
    B = sum(hot)
    delta = a * (a + hot[0]) * B * u * (1 - u) * (correct - incorrect)**2
    assert delta == (cached - fresh) * (a + B * correct) * (a + B * incorrect) * (a + B * p)
    print(truth, d, float(rho), float(u), float(fresh), float(cached - fresh))


def forced_floor(truth, rare, x):
    # Drive the implemented noisy voters, including the first transition
    # of each scaled query. No estimate of the voting bias goes to the code.
    class Rule:
        p = SimpleNamespace(names=range(2))
        constants = 0
        advance = 1
        scans = 0

        def groups(self):
            self.scans += 1
            return [(0, None)] if truth else []

        @staticmethod
        def mass(i, core):
            return 1
    rule = Rule()
    floor = ShiftedFloor(rule, 13)
    d = floor.d
    wrong = d + int(not truth)
    t = (1 << wrong) - 1
    if truth:
        t ^= (1 << (2 * d)) - 1
    transcript = iter((t >> i) & 1 for i in range(2 * d) for _ in range(29))
    def voter(): return next(transcript)

    class Tape:
        calls = 0
        scaled = 0
        tickets = 0

        def getrandbits(self, k):
            if k == 2:
                self.calls += 1
                return int(not rare or self.calls > 1)
            if k == 2 * d:
                return t
            assert k in (13, 4)
            return 0

        def randrange(self, n):
            if n == 9:
                self.scaled += 1
                return 0
            self.tickets += 1
            if not rare:
                assert n == 3 - int(truth)
                return 0
            if self.tickets == 1:
                assert n == 3 - int(truth)
                return int(not x)
            assert n == 2 + int(truth)
            return 0 if x else n - 1

    tape = Tape()
    y = floor.unmarked(voter, tape)
    assert next(transcript, None) is None
    if rare:
        assert tape.scaled == d and tape.tickets == 2 and rule.scans == 1 and y == (not x)
    else:
        assert not tape.scaled and tape.tickets == 1 and rule.scans == int(not truth) and y


def physical(yes, inv):
    m = named(yes, inv)
    rec = m.rec
    p = CheckBundles(rec.edit.program)
    sel = m.g.lift(m.g.default)
    w = gap_one(p, sel, 0) | (1 << int(np.argmax(p.old)))
    tap, sign = map(int, p.probe)
    charged = w ^ (1 << tap)
    assert int(w >> tap & 1) == sign and (charged >> tap & 1) == 1 - sign
    x = np.unpackbits(
        np.frombuffer(
            w.to_bytes(
                (p.N + 7) // 8,
                "little"),
            dtype=np.uint8),
        bitorder="little")[
        :p.N]
    # Price all edges at both fillings by their actual occupied ends.
    widths = len(p.old)
    assert np.array_equal(x[:widths], p.old)

    def cost():
        inner = x[widths:].reshape(-1, 12)
        price = -int(x.sum())
        price += 2 * sum(int(np.count_nonzero(inner[:, u] & inner[:, v])) for u, v in INTERNAL)
        price += 2 * int(np.count_nonzero(inner[:, 0] & p.first))
        price += 2 * int(np.count_nonzero(inner[:, 1] & (1 - p.first)))
        return price
    E = cost()
    assert E == -widths // 2 - 5 * len(p.first)
    x[tap] ^= 1
    gap = cost() - E
    assert gap in (1, 3, 5)
    left, right, y = p.links.T
    assert np.array_equal(x[left] ^ x[right], y)
    for bit in (0, 1):
        obs = sign | (bit << 28) | ((bit ^ 1) << 29)
        assert obs.bit_count() % 2 == x[tap]
        assert all(
            ((obs >> r) ^ (
                obs >> (
                    r +
                    1))) & 1 == int(
                not r) *
            sign for r in range(
                0,
                28,
                2))
    U = 3**(len(p.first) - 3 * p.V) << p.V
    rec.unit = U
    rec.fiber = SimpleNamespace(logical_count=1 << (p.N - len(p.links)), probe=(tap, sign),
                                uniform_logical=lambda rng: charged)
    rec.labels = range(rec.edit.program.m)

    def default(ids, rng):
        assert tuple(ids) == sel
        return w
    rec.shore = SimpleNamespace(lift=default)
    rec.law = SimpleNamespace(N=p.N, floor=E, energy={w: E, charged: E + gap}.__getitem__)
    pair = NoisyPair(rec)
    assert pair.charged == charged and pair.defect == gap
    R = 2 * p.N + 31
    assert pair.floor.h == (U - 1).bit_length() + 8 * R * gap
    # Force one complete debit then the first failing test on the next visit.

    class Tape:
        def __init__(self):
            self.checked = 0
            self.arms = 0

        def randrange(self, n):
            if n == NUM:
                self.checked += 1
                return 0 if self.checked <= R * gap else 1 << 19
            assert n == pair.a + 1
            self.arms += 1
            return 0

        def getrandbits(self, n):
            return int(n == 1)
    t = Tape()
    calls = []
    pair.floor.unmarked = lambda oracle, rng: calls.append(oracle) is None

    def oracle():
        return yes

    assert pair.draw(oracle, t) == (1, 0)
    assert t.checked == R * gap + 1 and t.arms == 2 and calls == [oracle, oracle]
    print("active, inverse, phase, gap, H, debit visits",
          yes, inv, sign, gap, pair.floor.h, t.checked)


if __name__ == '__main__':
    for truth in (False, True):
        law(truth)
        forced_floor(truth, False, False)
        for x in (False, True):
            forced_floor(truth, True, x)
        if '--heat' in sys.argv:
            physical(truth, not truth)
