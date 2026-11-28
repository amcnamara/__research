"""Literal, rank, winding and half-edge controls for the fixed-body exterior sampler."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import ceil, comb
from random import Random

from mixed_fano_port_completion import COHERENT_COST, MIXED_COST, packet_profile
from one_in_three_matchgate_gauges import rank
from shared_fano_nae_exteriors import fails, recognize, wire_packets
from thermal_fano_exterior_sampling import ExteriorLaw, ceil_log2, conditioned_model


def flatten(table, order):
    matrix = [[0]*4 for _ in range(4)]
    for word, weight in enumerate(table):
        a, b, c, d = ((word >> i) & 1 for i in order)
        matrix[2*a+b][2*c+d] = weight
    return matrix


def det3(a):
    return (a[0][0]*(a[1][1]*a[2][2]-a[1][2]*a[2][1])
            - a[0][1]*(a[1][0]*a[2][2]-a[1][2]*a[2][0])
            + a[0][2]*(a[1][0]*a[2][1]-a[1][1]*a[2][0]))


def transform(table, matrices):
    result = table
    for i, matrix in enumerate(matrices):
        new = []
        for word in range(16):
            a = (word >> i) & 1
            zero = word & ~(1 << i)
            new.append(matrix[a][0]*result[zero]+matrix[a][1]*result[zero | (1 << i)])
        result = new
    return result


def rank_controls():
    checked = 0
    orders = [(0, 1, 2, 3), (0, 2, 1, 3), (0, 3, 1, 2)]
    matrices = [((3, -4), (4, 3)), ((0, 1), (1, 0)), ((2, 1), (1, 1)), ((1, 1), (0, 2))]
    for t in (F(1, 4096), F(1, 5), F(1, 2), F(3, 4), F(1023, 1024)):
        for costs in (COHERENT_COST, MIXED_COST):
            f = [t**j for j in costs]
            minor = det3([[f[i+j] for j in range(3)] for i in range(3)])
            assert minor == t**3*(t-1)**3*(t+1) < 0
            original = [f[x.bit_count()] for x in range(16)]
            for mask in range(16):
                signed = [original[x ^ mask] for x in range(16)]
                changed = transform(signed, matrices)
                for order in orders:
                    assert rank(flatten(signed, order)) == rank(flatten(changed, order)) == 3
                    checked += 1
    seen = set()
    for values in product((-1, 0, 1), repeat=6):
        gate = [0]*16
        gate[0] = 1
        for pair, value in zip(combinations(range(4), 2), values):
            gate[sum(1 << i for i in pair)] = value
        gate[15] = gate[3]*gate[12]-gate[5]*gate[10]+gate[9]*gate[6]
        for parity in (0, 1):
            m = flatten([gate[x ^ parity] for x in range(16)], orders[0])
            seen.add(rank(m))
    assert seen == {1, 2, 4}
    return checked, 2*3**6


def difference_partitions(mask):
    bits = [1 << j for j in range(4) if mask & (1 << j)]
    if len(bits) <= 2:
        return [(mask,)] if mask else [()]
    if len(bits) == 3:
        return [(one, mask ^ one) for one in bits]
    return [(bits[0] | b, mask ^ bits[0] ^ b) for b in bits[1:]]


def winding_term(f, x, y, partition):
    difference = x ^ y
    m = difference.bit_count()
    start = (x & ~difference).bit_count()
    h = [f[start+i]*f[start+m-i] for i in range(m//2+1)]
    mixed = sum(block.bit_count() == 2 and (x & block).bit_count() == 1 for block in partition)
    if m <= 2:
        return h[mixed]
    if m == 3:
        return h[0]/3 if not mixed else (h[1]-h[0]/3)/2
    return (h[0]/3, h[1]/3, (h[2]-h[0]/3)/2)[mixed]


def winding_controls():
    checked = exchanges = 0
    for t in (F(1, 128), F(2, 3)):
        for costs in (COHERENT_COST, MIXED_COST):
            f = [t**j for j in costs]
            for signs in range(16):
                for x, y in product(range(16), repeat=2):
                    a, b = x ^ signs, y ^ signs
                    total = 0
                    for p in difference_partitions(x ^ y):
                        term = winding_term(f, a, b, p)
                        assert term >= 0
                        for block in p:
                            assert term == winding_term(f, (x ^ block) ^ signs, (y ^ block) ^ signs, p)
                            exchanges += 1
                        total += term
                    assert total == f[a.bit_count()]*f[b.bit_count()]
                    checked += 1
    return checked, exchanges


def half_edge_controls(law, rng):
    m = len(law.sites)
    n = 2*m
    weights = {mask: law.t**law.cost(mask) for mask in range(1 << n) if law.defects(mask) in (0, 2)}
    sums = {j: sum(value for mask, value in weights.items() if law.defects(mask) == j) for j in (0, 2)}
    assert sums[2] <= comb(m, 2)*law.t**-6*sums[0]
    counts = Counter()
    edges = 0
    scale = 1 << 12
    grid = [ceil(F((i+1)*scale, n))-ceil(F(i*scale, n)) for i in range(n)]
    kernel = {}
    for mask, weight in weights.items():
        bad = [j for j in range(m) if (mask >> (2*j) & 3) in (1, 2)]
        fixed = mask ^ sum(1 << (2*j) for j in bad)
        assert law.defects(fixed) == 0 and weight*law.t**6 <= weights[fixed]
        if bad:
            counts[fixed, tuple(bad)] += 1
        outgoing = 0
        row = {}
        for i, j in combinations(range(n), 2):
            next_mask = mask ^ (1 << i) ^ (1 << j)
            if next_mask not in weights:
                continue
            forward = F(2, n*n)*min(1, weights[next_mask]/weight)
            backward = F(2, n*n)*min(1, weight/weights[next_mask])
            assert weight*forward == weights[next_mask]*backward
            outgoing += forward
            edges += 1
            accept = ceil(scale*min(1, weights[next_mask]/weight))
            row[next_mask] = 2*grid[i]*grid[j]*accept
        assert outgoing <= 1
        row[mask] = scale**3-sum(row.values())
        kernel[mask] = row
    assert set(counts.values()) == {1} and len(counts) == (1 << m)*comb(m, 2)
    mask = 0
    for _ in range(96):
        mask = law.step(mask, 12, rng)
        assert mask in weights
    # Entire finite-bit kernel from zero, including the conditional acceptance step.
    distribution = Counter({0: 1})
    for _ in range(128):
        after = Counter()
        for start, weight in distribution.items():
            for end, multiplicity in kernel[start].items():
                after[end] += weight*multiplicity
        distribution = after
    normalizer = sum(weight for mask, weight in distribution.items() if not law.defects(mask))
    errors = [abs(F(distribution[mask], normalizer)*sums[0]/w-1)
              for mask, w in weights.items() if not law.defects(mask)]
    assert max(errors) < F(1, 100)
    return edges, max(errors)


def native_controls():
    rng = Random(65284)
    packets_checked = atoms = transitions = samples = 0
    cycles = set()
    largest_error = F(0)
    for wiring in (1, -1):
        joins = [((0, 4), (1, 4), 1), ((1, 4), (2, 4), -1), ((2, 4), (0, 4), wiring)]
        rows = wire_packets(3, joins, 1682)
        packets, _ = recognize(rows)
        incidence = Counter(v for packet in packets for v in packet.outside)
        shared = sorted(v for v, d in incidence.items() if d == 2)
        outside = set(incidence)
        body = {v: rng.randrange(2) for v in {abs(lit) for row in rows for lit in row}-outside}
        native = {frozenset(abs(lit) for lit in row if abs(lit) in outside): row
                  for row in rows if any(abs(lit) in outside for lit in row)}
        phase = 0
        for packet in packets:
            local = [native[frozenset(pair)] for pair in combinations(packet.outside, 2)]
            _, flip = packet_profile(packet, body)
            for site in set(packet.outside) & set(shared):
                phase ^= packet.default[site] ^ flip
            for port in product((0, 1), repeat=3):
                word = dict(zip(packet.ports, port))
                costs, flip = packet_profile(packet, word)
                for bits in product((0, 1), repeat=4):
                    word.update(zip(packet.outside, bits))
                    d = sum(word[v] ^ packet.default[v] ^ flip for v in packet.outside)
                    assert costs[d] == sum(fails(row, word) for row in local)
                    packets_checked += 1
        cycles.add(phase)
        pins = {v: rng.randrange(2) for v in outside-set(shared)}
        t = F(2, 3)
        law, body_weight = conditioned_model(rows, body, pins, t)
        edges, error = half_edge_controls(law, rng)
        transitions += edges
        largest_error = max(largest_error, error)
        for subset in range(1 << len(shared)):
            extended = pins | {v: int(j%2) for j, v in enumerate(shared) if (subset >> j) & 1}
            conditioned = ExteriorLaw(packets, body, extended, t)
            exact = 0
            for word in range(1 << len(conditioned.sites)):
                mask = conditioned.coherent_mask(word)
                full = body | conditioned.decode(mask)
                w = t**sum(fails(row, full) for row in rows)
                assert w == body_weight*t**conditioned.cost(mask)
                exact += w
                atoms += 1
            assert body_weight*conditioned.relative_partition(F(1, 10), F(1, 16), rng) == exact
            for _ in range(4):
                drawn = conditioned.sample(F(1, 10), rng)
                assert set(drawn) == outside and all(drawn[v] == x for v, x in extended.items())
                samples += 1
    assert cycles == {0, 1}
    for val in (F(1, 7), F(1), F(5, 4), F(8), F(257, 256), F(65537)):
        j = ceil_log2(val)
        assert val <= 2**j and (not j or 2**(j-1) < val)
    return packets_checked, atoms, transitions, samples, largest_error


if __name__ == '__main__':
    cuts, pf = rank_controls()
    print(f'Verified rank three on {cuts} signed cuts and after independent invertible changes on each. '
          f'All {pf} Pfaffian controls had allowed ranks.')
    pairs, exchanges = winding_controls()
    print(f'All {pairs} local pair weights and {exchanges} signed winding exchanges matched exactly.')
    native, atoms, moves, draws, error = native_controls()
    print(f'Checked {native} literal six-row packet words, {atoms} pinned full weights, '
          f'{moves} detailed-balance moves, and {draws} bounded-bit draws on both cycle signs.')
    print(f'After 128 steps of the literal 12-bit kernel, maximum accepted-word relative error {float(error):.8g}.')
