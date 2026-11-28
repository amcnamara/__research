"""Exact passive chart controls for general signed ordered clause packets."""
from fractions import Fraction as F
from itertools import product
from math import prod
from random import Random
from unittest.mock import patch

import passive_packet_perfect_sample as physical
from check_passive_packet_sample import components
from interior_selector_marginal import W, bridge, private

CLAUSES = ((1, -2, 3), (-2,), (3, -1), (-3, 1, 1), (-1, -3, 2))
BITS = (0, 1)


def truths(clause, word):
    padded = tuple(clause) + (clause[-1],)*(3-len(clause))
    return tuple(word[abs(v)-1] ^ int(v < 0) for v in padded)


def printed_rows(selector, gate, literals):
    first, second, third = literals
    values = (selector, 1-first, gate)
    forbidden = ((0, 0, 1), (0, 1, 1), (1, 0, 1), (1, 1, 0))
    return tuple(int(values != row) for row in forbidden) + (int(not gate or second or third),)


def exact_source_checks():
    lam = F(1, 16)
    ring = physical.PacketRing.from_clauses(3, CLAUSES, 1, 1, 1)
    assert max(map(len, ring.ports)) <= 33
    gates = [block for block in ring.blocks if block.kind == "clause"]
    weights = {}
    compared = 0
    for word in product(BITS, repeat=3):
        occupied = frozenset(i for i, b in enumerate(word) if b)
        weights[word] = lam**sum(word)
        for j, (row, block) in enumerate(zip(CLAUSES, gates)):
            values = truths(row, word)
            for selector in BITS:
                marks = occupied | ({2*ring.n + j} if selector else set())
                rows = block.options(block.control_values(marks), 1, 1)
                assert rows == [printed_rows(selector, g, values) for g in BITS]
                summed = sum(lam**body.count(0) for body in rows)
                expected = (1+lam if any(values[1:]) else
                            1+lam**2 if not selector or values[0] else 2*lam)
                assert summed == expected
                if selector == 0:
                    weights[word] *= summed
                compared += 2
    overlap = max(sum(any(abs(lit) == i for lit in row) for row in CLAUSES) for i in (1, 2, 3))
    inflation = (1+lam)/(1+lam**2)
    pinned = 0
    for pins in product((-1, 0, 1), repeat=3):
        center = tuple(int(b == 1) for b in pins)
        for word in weights:
            if all(b == -1 or b == x for b, x in zip(pins, word)):
                distance = sum(x != y for x, y in zip(center, word))
                assert weights[word] / weights[center] <= (lam * inflation**overlap)**distance
                pinned += 1
    return compared, pinned


def native_checks():
    rng = Random(728)
    ring = physical.PacketRing.from_clauses(3, CLAUSES, 1, 1, 1)
    sites = range(len(ring.ports))
    rho, kappa = F(W+2, W-1), F(3, W-1)
    lam = F(2559, 2560)
    p = rho**31 * lam * ((1+lam)/(1+lam**2))**6
    split = comparisons = 0
    for _ in range(192):
        center = frozenset(rng.sample(range(3), rng.randrange(4)))
        free = [v for v in sites if v not in center]
        marks = frozenset(rng.sample(free, rng.randrange(1, 8)))
        raw = frozenset(v for v in marks if v < 3)
        selectors = frozenset(v-3 for v in marks if 3 <= v < ring.cut_start)
        cuts = frozenset(v for v in marks if v >= ring.cut_start)
        reference = ring.mass(center)
        mass = ring.mass(center | marks)
        parts = components(ring.ports, marks)
        split += len(parts) > 1
        assert F(mass, reference) == prod(F(ring.mass(center | c), reference) for c in parts)
        equality = [block.sites for block in ring.blocks if block.kind == "equality"]
        boundary = sum(((u-3 in selectors) != (v-3 in selectors)) for u, v in equality)
        selector_bound = (2 * rho**22 / lam)**len(selectors) * lam**boundary
        assert ring.mass(center | raw) <= reference * p**len(raw)
        assert mass <= reference * p**len(raw) * selector_bound * kappa**len(cuts)
        comparisons += 1

    original = physical.weighted_index
    for _ in range(32):
        fixed = frozenset(i for i in range(ring.cut_start) if rng.randrange(2))
        probabilities = []

        def record(weights, source):
            pick = original(weights, source)
            probabilities.append(F(weights[pick], sum(weights)))
            return pick

        with patch.object(physical, "weighted_index", record):
            raw, tau, aux, colors = ring.complete(fixed, rng)
        gate_bits, reward_bits = aux[:len(CLAUSES)], aux[len(CLAUSES):]
        assert len(gate_bits) == len(CLAUSES) and len(reward_bits) == ring.N
        body = [int(tau[i] or not x) for i, x in enumerate(raw)]
        for j, row in enumerate(CLAUSES):
            body.extend(printed_rows(tau[3+j], gate_bits[j], truths(row, raw)))
        body.extend(int(t or not y) for t, y in zip(tau, reward_bits))
        for u, v in equality:
            s, t = tau[u-3], tau[v-3]
            body.extend((int(not s or t), int(not t or s)))
        factors = [(private(c), bridge(1)) for c in body]
        factors.append((private(tau[0], True), bridge(1, 1)))
        tables = [matrix for pair in factors for matrix in pair]
        atom = prod(m[x][y] for m, x, y in zip(tables, colors, colors[1:]+colors[:1], strict=True))
        assert F(atom, ring.mass(fixed, True)) == prod(probabilities)

    # Exercise pinned support and the raw/selector/auxiliary return path at finite
    # strengths. The gas stub exposes its weights and supplies a fixed collection.
    pins = {0: 1, 1: 0}
    center = frozenset((0,))

    def check_gas(ports, activity, envelope, source):
        assert activity(frozenset((0,))) == activity(frozenset((1,))) == 0
        assert activity(frozenset((2,))) == F(ring.mass(center | {2}), ring.mass(center))
        bad = frozenset(range(ring.n, ring.n + ring.N//2 + 1))
        assert activity(bad) == 0
        return (frozenset((2,)),)

    with patch.object(physical, "perfect_gas", check_gas):
        raw, tau, _, _ = ring.sample(rng, raw_pins=pins)
    assert raw == (1, 0, 1) and not any(tau)
    return comparisons, split


if __name__ == "__main__":
    rows, pins = exact_source_checks()
    comparisons, split = native_checks()
    print(f"Verified {rows} literal private gate words, {pins} pinned source ratios, "
          f"{comparisons} native mixed-support comparisons ({split} disconnected), "
          "32 exact physical completion atoms, and the pinned sampling interface.")
