"""Selector-majority barriers and the full versus passive single-port odds telescope."""

from fractions import Fraction as F
from itertools import product
from math import comb, isqrt, prod

from interior_selector_marginal import mul
from one_port_log_odds_sum import add, full_weight, packet, site, trace, transition
from passive_clause_packet_controls import printed_rows, truths
from two_block_raw_spin_search import private_ports

BITS = (0, 1)


def gate_error_bijection():
    cases = 0
    for before in product(BITS, repeat=3):
        for after in product(BITS, repeat=3):
            for t, old in product(BITS, repeat=2):
                change = (t & (1-before[0])) ^ (t & (1-after[0]))
                new = old ^ change
                x, y = printed_rows(t, old, before), printed_rows(t, new, after)
                assert x[:4].count(0) == y[:4].count(0)
                assert abs(x.count(0)-y.count(0)) <= 1 and new ^ change == old
                cases += 1
    return cases


def selector_counts(raw, clauses):
    """Coefficient by selector Hamming weight of the positive cyclic physical transfer."""
    sites = [("pin", (x,)) for x in raw]+[("gate", truths(c, raw)) for c in clauses]
    n = (isqrt(len(sites)-1)+1)**2
    sites.extend([("idle", ())]*(n-len(sites)))
    result = [0]*(n+1)
    for first in BITS:
        prefix = {(first, first): site(*sites[0], first)}
        for kind, vals in sites[1:]:
            updated = {}
            for (last, count), value in prefix.items():
                for bit in BITS:
                    index = (bit, count+bit)
                    term = mul(value, transition(kind, vals, last, bit))
                    updated[index] = add(updated[index], term) if index in updated else term
            prefix = updated
        for (last, count), value in prefix.items():
            boundary = packet((int(not last or first), int(not first or last)))
            result[count] += trace(mul(mul(value, boundary), packet((first,), probe=True)))
    return result


def physical_path(original):
    first, owners = private_ports(original, 1)
    width = len(owners)+1
    clauses = first+[tuple(x+width if x > 0 else x-width for x in c) for c in first]
    masses = {}
    for raw in product(BITS, repeat=2*width):
        counts = selector_counts(raw, clauses)
        n = len(counts)-1
        assert all(counts) and sum(counts) == full_weight(raw, clauses, True)
        masses[raw] = sum(counts), sum(counts[:n//2+1])
    length = width-1
    different = 0
    for order in (list(range(length)), list(reversed(range(length)))):
        path = [tuple(int(i in order[:j]) for i in range(length)) for j in range(length+1)]
        endpoint = [[sum(value[b] for word, value in masses.items() if word[1:width] == mask)
                     for b in BITS] for mask in path]
        relative = []
        for j, index in enumerate(order):
            eligible = [(word, value) for word, value in masses.items()
                        if all(i == index or word[1+i] == path[j][i] for i in range(length))]
            odds = []
            for b in BITS:
                weights = [sum(value[b] for word, value in eligible if word[1+index] == x) for x in BITS]
                odds.append(F(weights[1], weights[0]))
                assert odds[-1] == F(endpoint[j+1][b], endpoint[j][b])
            theta_before, theta_after = (F(p, z) for z, p in endpoint[j:j+2])
            relative.append(odds[0]/odds[1])
            assert relative[-1] == theta_before/theta_after
            different += int(relative[-1] != 1)
        assert prod(relative) == F(endpoint[0][1], endpoint[0][0])/F(endpoint[-1][1], endpoint[-1][0])
    return len(masses), different


def cube_weights():
    n = 8
    edges = [(i, i ^ (1 << axis)) for i in range(n) for axis in range(3) if not i & (1 << axis)]
    cuts = [sum(((s >> i) ^ (s >> j)) & 1 for i, j in edges) for s in range(1 << n)]
    assert all(c >= min(s.bit_count(), n-s.bit_count()) for s, c in enumerate(cuts))
    zeta = F(1, 64)
    # The cube has expansion one. Each flipped selector can save at most one work unit.
    weights = {}
    for raw in range(4):
        for s, cut in enumerate(cuts):
            work = sum(((s >> i) ^ (raw >> (i % 2))) & 1 for i in range(n))
            weights[raw, s] = F(1, 4)**(4*cut+work)
            b = int(2*s.bit_count() > n)
            if s not in (0, 255):
                homogeneous_selectors = 255*b
                homogeneous = sum((b ^ (raw >> (i % 2))) & 1 for i in range(n))
                assert weights[raw, s] <= F(1, 4)**homogeneous*zeta**((s ^ homogeneous_selectors).bit_count())
    biases = [(1, 0, 0, 0), (0, 2**20, 3, 1), (0, 0, 0, 1)]
    levels = (F(1, 4), F(1, 2), F(1, 4))
    law = {}
    tested = 0
    for level, bias in enumerate(biases):
        normalization = sum(value*bias[raw] for (raw, _), value in weights.items())
        for (raw, s), value in weights.items():
            if bias[raw]:
                law[level, raw, s] = levels[level]*bias[raw]*value/normalization
        for r in range(1, 5):
            tail = sum(F(comb(n, j))*zeta**j for j in range(r, 5))
            for phase in BITS:
                eligible = {s for s in range(256) if int(s.bit_count() > 4) == phase}
                denominator = sum(v for (l, _, s), v in law.items() if l == level and s in eligible)
                numerator = sum(v for (l, _, s), v in law.items()
                                if l == level and s in eligible and min(s.bit_count(), n-s.bit_count()) >= r)
                assert numerator <= tail*denominator
                tested += 1
    assert sum(law.values()) == 1
    return law, levels, tested


def tempering_check():
    law, levels, tested = cube_weights()
    n, cap = 8, 2
    r = (n-cap+1)//2
    geometry = 0
    for before in range(256):
        for after in range(256):
            if before.bit_count() <= 4 < after.bit_count() and (before ^ after).bit_count() <= cap:
                assert max(before.bit_count(), n-after.bit_count()) >= r
                geometry += 1
    cold = {state: (p/levels[0] if state[0] == 0 else 0) for state, p in law.items()}
    def phase(state):
        return state[2].bit_count() > 4

    initial_active = sum(p for state, p in cold.items() if phase(state))
    shell = sum(p for (_, _, s), p in law.items() if min(s.bit_count(), n-s.bit_count()) >= r)
    survivors = {state: (0 if phase(state) else p) for state, p in cold.items()}

    def update(mu, swap, raw_mask, selector_mask):
        out = dict.fromkeys(law, F(0))
        for (level, raw, s), mass in mu.items():
            state = level, raw, s
            dest = (swap.get(level, level), raw ^ raw_mask, s ^ selector_mask)
            moved = mass*min(F(1), law.get(dest, 0)/law[state])
            out[state] += mass-moved
            if moved:
                out[dest] += moved
        return out

    total = cold
    for time, (pair, raw_mask, selector_mask) in enumerate(
            [((0, 1), 1, 3), ((1, 2), 2, 12), ((0, 2), 3, 48), ((0, 1), 3, 192)]*2, 1):
        a, b = pair
        swap = {a: b, b: a}
        assert selector_mask.bit_count() <= cap
        assert update(law, swap, raw_mask, selector_mask) == law
        total = update(total, swap, raw_mask, selector_mask)
        assert all(p <= law[state]/levels[0] for state, p in total.items())
        trial = update(survivors, swap, raw_mask, selector_mask)
        survivors = {state: (0 if phase(state) else p) for state, p in trial.items()}
        assert 1-sum(survivors.values()) <= initial_active+(time+1)*shell/levels[0]
    # A true global level and selector involution preserves the same test law exactly.
    for state, p in law.items():
        level, raw, s = state
        image = (2-level, raw ^ 3, s ^ 255) if level != 1 else state
        assert law[image] == p
    return tested, geometry, time, len(law)


def constant_checks():
    u = F(101, 100)*(1+F(1, 6400))*(1+F(1, 2**96))**2
    assert u**32 < 2 and F(21503, 8192)-1 > F(3, 2)
    assert F(8)-F(1, 16)+F(2, 21504) < 8
    # The affine comparisons are exact at the smallest strength and have nonnegative slopes.
    for nu in (21504, 2**18, 10**9):
        assert F(nu, 8)+F(1, 2) >= F(46, 47)*F(nu, 16)+F(1, 47)*(3*nu+2)
        assert F(17*nu, 24)+F(1, 2) >= F(5, 6)*F(nu, 4)+F(1, 6)*(3*nu+2)
    assert F(1, 8)-3*F(1, 48) == F(1, 16)
    # Both endpoint old-test losses are disjoint for every signed nonempty padded OR.
    cases = 0
    for width in (1, 2, 3):
        for signs in product(BITS, repeat=width):
            assert int(not any(signs))+int(all(signs)) <= 1
            cases += 1
    return cases


if __name__ == "__main__":
    print("Coupled gate changes and complementary old clauses:", gate_error_bijection(), constant_checks())
    print("Raw words and nonidentical released odds in two port orders per fixture:",
          [physical_path(rows) for rows in (((1,), (1,)), ((1,), (-1,)))])
    print("Biased phase tails, crossing pairs, invariant maps and positive states:", tempering_check())
