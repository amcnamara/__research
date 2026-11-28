"""Lift the literal clone walk to an unbiased coherent rounding after every history."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import lcm, prod
from random import Random

from active_core_sets_on_the_split_expander import EXPECTED
from failed_clause_walk_on_paired_expander_sites import frontend, oriented_graph, pin_rows
from repairing_printed_failed_clauses import failed
from walking_after_mandatory_occurrence_splitting import SplitRows


def round_weight(s, d, z):
    return s if z else d-s


def neutral_weights(s, d, z):
    """Three outcomes are delete the left one, add the right one, and hold."""
    return tuple(round_weight(s+delta, d, z) for delta in (-1, 1, 0))


def work_probability(s, d, z, increase):
    if increase and z == 0:
        return F(1, d-s)
    if not increase and z == 1:
        return F(1, s)
    return F(0)


def integer_choice(weights, rng):
    ticket = rng.randrange(sum(weights))
    for i, w in enumerate(weights):
        if ticket < w:
            return i
        ticket -= w
    raise AssertionError("invalid three-choice table")


def round_probability(model, raw, shadow):
    return prod(F(round_weight(sum(raw[v-1] for v in vs), len(vs), shadow[i-1]), len(vs))
                for i, vs in model.fibers.items())


def native_histories():
    records = checks = 0
    for base in ([(1, -2, 3), (-1, 2, -3)], [(1, 2, 3), (-3, -1, 2), (-2, 1, -3)]):
        model = SplitRows(base)
        owner = {v: i for i, fiber in model.fibers.items() for v in fiber}
        for raw in product(range(2), repeat=model.clones):
            raw_law = {z: round_probability(model, raw, z) for z in product(range(2), repeat=3)}
            for j, row in enumerate(model.effective):
                if not failed(row, raw):
                    continue
                outcomes = [Counter() for _ in range(3)]
                for z, p in raw_law.items():
                    if not p:
                        continue
                    for slot in range(3):
                        i = owner[abs(row[slot])] if slot < len(row) else owner[abs(row[0])]
                        fiber = model.fibers[i]
                        s, d = sum(raw[v-1] for v in fiber), len(fiber)
                        if j < len(base):
                            flip = work_probability(s, d, z[i-1], raw[abs(row[slot])-1] == 0)
                            zz = z[:i-1]+(1-z[i-1],)+z[i:]
                            outcomes[slot][z] += p*(1-flip)/3
                            outcomes[slot][zz] += p*flip/3
                        else:
                            probs = neutral_weights(s, d, z[i-1])
                            outcomes[slot][z] += p*F(probs[slot], sum(probs))
                for slot, law in enumerate(outcomes):
                    following = list(raw)
                    if slot < len(row):
                        following[abs(row[slot])-1] ^= 1
                    assert sum(law.values()) == F(1, 3)
                    for z in raw_law:
                        assert law[z] == round_probability(model, following, z)/3
                        checks += 1
                    records += 1
    return records, checks


def local_charge(x, y, h, l, pinned):
    """Forty-nine times the old charge, retaining the guards at a singly active P site."""
    if not (x or y):
        return 0
    if not pinned:
        return 50
    if x and y:
        return 49
    return 49+21*(h+l)-14*h*l


def drift_controls():
    pin_min = F(0)
    for w in product(range(2), repeat=5):
        changes = F(0)
        for row in pin_rows(1, 2, 3, 4, 5):
            if failed(row, w):
                for v in row:
                    i = abs(v)-1
                    shifted = w[:i]+(1-w[i],)+w[i+1:]
                    gain = local_charge(*shifted[:4], True)-local_charge(*w[:4], True)
                    changes += F(gain, 49*(7,7,8,8,6)[i])
        assert changes >= -F(int(bool(w[0] or w[1])), 28)
        pin_min = min(pin_min, changes)
    minimum = None
    for origin_p, w in product(range(2), product(range(2), repeat=8)):
        for tail in (0, 1):
            if not w[tail] or w[4] or w[5]:
                continue
            def charge(word):
                return local_charge(*word[:4], origin_p)+local_charge(*word[4:], 1-origin_p)
            change = F(0)
            for pos in (tail, 4, 5):
                after = w[:pos]+(1-w[pos],)+w[pos+1:]
                d = 6+(origin_p if pos < 4 else 1-origin_p)
                change += F(charge(after)-charge(w), 49*d)
            assert change >= F(17, 147)
            minimum = change if minimum is None else min(change, minimum)
    drift = (F(17, 147)-F(1, 112))*F(3, 17)-F(1, 56)
    assert drift == F(13, 13328)
    assert drift*F(7,22)/24 > F(1, 2**17)
    assert minimum == F(17, 147) and pin_min == -F(1, 28)
    return minimum, pin_min


def run_marked(k, horizon, rng):
    old = frontend(k, oriented_graph(k, rng))
    model = SplitRows(old)
    raw = [0]*model.clones
    shadow, owner, counts = [0]*(7*k), {}, {}
    for i, fiber in model.fibers.items():
        role = 0 if i <= 2*k else 1 if i <= 4*k else 2+(i-4*k-1)%3
        for v, b in zip(fiber, EXPECTED[role]):
            raw[v-1], owner[v] = int(b), i
        counts[i] = EXPECTED[role].count('1')
        shadow[i-1] = int(rng.randrange(len(fiber)) < counts[i])
    stats = Counter()
    for _ in range(horizon):
        j = rng.randrange(len(model.effective))
        row = model.effective[j]
        if j >= len(old):
            if not failed(row, raw):
                continue
            i = owner[abs(row[0])]
            choices = neutral_weights(counts[i], len(model.fibers[i]), shadow[i-1])
            slot = integer_choice(choices, rng)
            if slot < 2:
                pos = abs(row[slot])-1
                raw[pos] ^= 1
                counts[i] += 2*raw[pos]-1
            stats["native descents"] += 1
        else:
            slot = rng.randrange(3)
            pos = abs(row[slot])-1
            i = owner[pos+1]
            s, d = counts[i], len(model.fibers[i])
            real, proposed = bool(failed(row, raw)), bool(failed(old[j], shadow))
            a = work_probability(s, d, shadow[i-1], raw[pos] == 0) if real else F(0)
            b = F(int(proposed), d)
            den = lcm(a.denominator, b.denominator)
            rank = rng.randrange(den)
            live, ideal = rank < a*den, rank < b*den
            if live != ideal:
                assert any(0 < counts[abs(v)] < len(model.fibers[abs(v)]) for v in old[j])
                stats["discrepancies"] += 1
            if real:
                raw[pos] ^= 1
                counts[i] += 2*raw[pos]-1
                stats["native work steps"] += 1
            shadow[i-1] ^= int(live)
        if counts[i] in (0, len(model.fibers[i])):
            assert shadow[i-1] == int(counts[i] != 0)
    assert stats["discrepancies"] and stats["native work steps"] and stats["native descents"]
    return stats


if __name__ == "__main__":
    print("Native outcomes and conditional shadow atoms:", *native_histories())
    print("Extremal weighted arc and pin drift:", *drift_controls())
    print("Actual marked trace:", dict(run_marked(16, 120000, Random(23917))))
