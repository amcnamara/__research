"""Exact finite controls for hot/cold banks, tempering collars and shell decoding."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import comb


def display_probability(p):
    if 0 < p < Fraction(1, 10**300):
        return "<1e-300"
    if 1 - Fraction(1, 10**12) < p < 1:
        return ">1-1e-12"
    return f"{float(p):.6g}"


def local_weight(q, s):
    # Six mutually conflicting choices of a single proper old NAE clause.
    # q^8 is the original energy fugacity. Pinning every absolute site weakly
    # to one common reference leaves just the two explicit constant ground words.
    scale, j, r, passive, jp = 8, 6, 12, 4, 32
    field = q**s * (1 + q**(1 + scale * jp * s))**passive
    body = 0
    for occupied in range(7):
        energy = scale * j * (comb(occupied, 2) + (1 - s) * occupied) + occupied
        rewards = (1 + q)**(r * occupied) * (1 + q**(scale + 1))**(r * (6 - occupied))
        body += comb(6, occupied) * q**energy * rewards
    return field * body


def selector_counts(q, n=8):
    g = local_weight(q, 1) / local_weight(q, 0)
    # Use a cycle for a small transparent collar test. The theorem uses the
    # two fixed expansion constants on its growing selector/reference graphs.
    counts = Counter()
    for s in range(1 << n):
        disagreement = sum(((s >> i) ^ (s >> ((i + 1) % n))) & 1 for i in range(n))
        counts[s.bit_count(), disagreement] += 1
    scale_strength = 8 * 24
    weights = [0] * (n + 1)
    for (on, boundary), multiplicity in counts.items():
        # A common denominator clears all rational weights.
        weights[on] += (multiplicity * g.numerator**on * g.denominator**(n - on)
                        * q.numerator**(scale_strength * boundary)
                        * q.denominator**(scale_strength * (n - boundary)))
    return g, weights


def measures():
    fugacities = [1, Fraction(999, 1000), Fraction(99, 100), Fraction(49, 50),
                  Fraction(11, 12), Fraction(3, 4), Fraction(1, 4), Fraction(1, 10)]
    tables = {}
    for raw in fugacities:
        q = Fraction(raw)
        g, mass = selector_counts(q)
        z = sum(mass)
        a = Fraction(sum(mass[7:]), z)
        collar_given_outside = Fraction(mass[6], sum(mass[:7]))
        if q in (Fraction(999, 1000), Fraction(99, 100), Fraction(49, 50)):
            assert g < 1 and a < Fraction(1, 20)
            # Global selector inversion cancels its full consistency energy.
            for on in (7, 8):
                assert Fraction(mass[on], mass[8 - on]) == g**(2 * on - 8) < 1
        # The raw base selector at a named site is exchangeable under cycle shifts.
        sign = Fraction(sum((8 - 2 * i) * w for i, w in enumerate(mass)), 8 * z)
        tables[q] = mass, a, sign
        print(f"fugacity {q!s:>8}: activation field {float(g):.6f}, active-ball mass {display_probability(a)}, "
              f"outer collar conditional mass {display_probability(collar_given_outside)}")
    _, hot, _ = tables[Fraction(1)]
    assert hot == Fraction(9, 256)
    _, cold, cold_sign = tables[Fraction(1, 10)]
    intermediate_mass, target, target_sign = tables[Fraction(11, 12)]
    assert cold < Fraction(1, 10000) and cold_sign > Fraction(9, 10)
    assert target > Fraction(999, 1000) and target_sign < -Fraction(9, 10)
    bank_lower = target**2 / ((hot + cold) / 2)
    assert bank_lower > 50
    outside_sign = Fraction(sum((8 - 2 * i) * w for i, w in enumerate(intermediate_mass[:7])),
                            8 * sum(intermediate_mass[:7]))
    assert outside_sign > Fraction(9, 10)
    print(f"hot/cold bank relative-second-moment lower bound {float(bank_lower):.5f}, "
          f"target mark {float(target_sign):.5f}, conditional outside mark {float(outside_sign):.5f}")
    return tables


def exchange_control(tables):
    hot = tables[Fraction(1)][0]
    target = tables[Fraction(11, 12)][0]
    product_weights = {(i, j): hot[i] * target[j] for i, j in product(range(9), repeat=2)}
    outside = {(i, j) for i, j in product_weights if max(i, j) < 7}
    total_outside = sum(product_weights[x] for x in outside)
    # Five symmetric proposals: exchange the words or move one count by +/-1.
    # Rejected proposals (including moves beyond the box) hold.
    outgoing = 0
    updated = {x: 5 * product_weights[x] if x in outside else 0 for x in product_weights}
    for i, j in outside:
        w = product_weights[i, j]
        for y in ((j, i), (i + 1, j), (i - 1, j), (i, j + 1), (i, j - 1)):
            if y not in product_weights:
                continue
            flow = min(w, product_weights[y])
            updated[i, j] -= flow
            updated[y] += flow
            if y not in outside:
                assert y != (j, i) and max(i, j) == 6
                outgoing += flow
    incoming = sum(value for x, value in updated.items() if x not in outside)
    assert incoming == outgoing
    distance = sum(abs(mass - (5 * product_weights[x] if x in outside else 0))
                   for x, mass in updated.items())
    assert distance == 2 * outgoing
    bound = Fraction(hot[6], sum(hot[:7])) + Fraction(target[6], sum(target[:7]))
    assert 0 < Fraction(outgoing, 5 * total_outside) <= bound
    print(f"81 two-temperature states: exact conditional exit and one-step TV {float(Fraction(outgoing, 5 * total_outside)):.6g}")


def shell_control():
    # Unintegrated energy shells of one complete six-choice conflict clause.
    # Binomial multiplicities enumerate all individual reward bit patterns.
    rewards, passive, jp, j = 2, 1, 4, 3
    shells, good = Counter(), Counter()
    for s, occupied in product(range(2), range(7)):
        fixed = j * (comb(occupied, 2) + (1 - s) * occupied)
        selected = comb(6, occupied)
        free = rewards * occupied + passive * (1 - s)
        for u, v in product(range(rewards * (6 - occupied) + 1), range(passive * s + 1)):
            energy = fixed + u + jp * v
            ways = selected * 2**free * comb(rewards * (6 - occupied), u) * comb(passive * s, v)
            shells[energy] += ways
            if occupied - comb(occupied, 2) > Fraction(3, 4):
                good[energy] += ways
    assert sum(shells.values()) == 2**(7 + 6 * rewards + passive)
    flat_success = sum(Fraction(good[e], shells[e]) for e in shells) / len(shells)
    for q in (Fraction(1, 2), Fraction(1, 8), Fraction(3, 4), Fraction(1)):
        target_success = sum(good[e] * q**e for e in shells) / sum(count * q**e for e, count in shells.items())
        assert flat_success >= target_success / len(shells)
        assert max(Fraction(good[e], shells[e]) for e in shells) >= target_success
    print(f"{len(shells)} exact energy shells with {sum(shells.values())} microscopic words; flat success {float(flat_success):.6f}")


def decode_sets():
    # Two genuinely overlapping old clauses and all 12 choice-vertex bits.
    clauses = [(1, 2, 3), (1, -2, -3)]
    patterns = []
    for c, row in enumerate(clauses):
        for w in range(8):
            literals = [((w >> (abs(v) - 1)) & 1) ^ (v < 0) for v in row]
            if len(set(literals)) == 2:
                patterns.append((c, w))
    conflict = [(i, j) for i, j in combinations(range(len(patterns)), 2)
                if patterns[i][0] == patterns[j][0] or patterns[i][1] != patterns[j][1]]
    for selected in range(1 << len(patterns)):
        leftovers = selected
        edges = 0
        for i, j in conflict:
            pair = (1 << i) | (1 << j)
            edges += selected & pair == pair
            if leftovers & pair == pair:
                leftovers ^= 1 << i
        kept = [patterns[i] for i in range(len(patterns)) if (leftovers >> i) & 1]
        assert len(kept) >= selected.bit_count() - edges
        assert len({old for _, old in kept}) <= 1 and len({c for c, _ in kept}) == len(kept)
    print(f"{1 << len(patterns)} sets of local assignments passed greedy native decoding")


if __name__ == "__main__":
    exchange_control(measures())
    shell_control()
    decode_sets()
