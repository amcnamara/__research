"""Exact geometric and private-state checks for the dense all-frustrated barrier."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from random import Random

from budgeted_cuts_on_euler_clause_orders import triangle_law
from check_affine_xor_path_evidence import direct_loss
from joint_parity_messages_for_clause_windows import BlockWindowLaw
from walls_on_three_frustrated_triangle_laps import (
    PATTERNS, class_laps, cut_conductance, distinct_nearby, host_edges, joint_loss, packed_records,
    planted_heat_bath, planted_weight_ratios, planted_word, positions_by_triangle, private_scores,
    private_weight, simplify_laps, walls,
)


def layout(n, seed):
    rng = Random(seed)
    while True:
        order = class_laps(n, rng)
        if distinct_nearby(order):
            return order


def literal_and_flow():
    order = layout(4, 73)
    n, length = 4, len(order)
    geometry = packed_records(order)
    assert len(set(geometry)) == 4**n
    checker = sum(1 << i for i in range(1, length, 2))
    mask = (1 << length)-1
    law = triangle_law(order, [(0, 1)]*length, frustrated=range(n))
    switches = [int(i >= length//2) for i in range(length)]
    mixed_types = [None]*length
    for i, mark in enumerate(order):
        mixed_types[mark] = switches[i], 1-switches[i]
    mixed = triangle_law(order, mixed_types, frustrated=range(n))
    assert len(law.clauses) == 51*n
    records = 0
    for b in geometry:
        previous_bit = ((b << 1) & mask) | (b >> (length-1))
        changes = b ^ previous_bit
        w = walls(b ^ checker, length)
        base = (3*length+w)//2
        for h in range(1 << length):
            defects = ((h ^ ~b) & changes).bit_count()
            assert joint_loss(b, h, length) == base+defects
            records += 1
    rng = Random(53)
    for _ in range(256):
        b, h = rng.choice(geometry), rng.randrange(1 << length)
        word = dict.fromkeys(law.core.variables, 0)
        by_mark = {m: b >> i & 1 for i, m in enumerate(order)}
        for j in range(n):
            word[2*j+2] = word[2*j+1] ^ by_mark[3*j]
            word[2*j+3] = word[2*j+2] ^ by_mark[3*j+1]
        extra = 0
        for i, f in enumerate(law.transfers):
            u, v = f.packet.edge
            assert (word[u] ^ word[v]) == (b >> i & 1)
            word[f.packet.left] = h >> i & 1
            helper = rng.randrange(2)
            word[f.packet.helpers[0]] = helper
            extra += not (helper or (h >> i & 1) or (h >> ((i+1) % length) & 1))
        assert direct_loss(law.clauses, word) == joint_loss(b, h, length)+extra
        for i, f in enumerate(mixed.transfers):
            word[f.packet.left] = (h >> i & 1) ^ switches[i]
            word[f.packet.helpers[0]] = 1
        assert abs(direct_loss(mixed.clauses, word) - joint_loss(b, h, length)) <= 4
    scores, scale = private_scores(order)
    assert sum(scores)*scale == BlockWindowLaw(law).full_mass()
    flows = []
    for penalty in (2, 8, 32, 256):
        if penalty != 256:
            at_penalty, _ = private_scores(order, penalty)
        else:
            at_penalty = scores
        low, high, edges = cut_conductance(order, at_penalty)
        assert low == high
        flows.append((penalty, low, edges))
    for orientation in PATTERNS:
        b, z = planted_word(order, orientation)
        assert b in geometry and walls(z, length) <= 2
        assert joint_loss(b, (~b)&mask, length) == (3*length+walls(z, length))//2
    return records, len(scores), flows


def wall_and_expansion_controls():
    results = []
    for n in (8, 12, 20):
        order = layout(n, 861+n)
        positions = positions_by_triangle(order)
        masks = [sum(1 << i for i in p) for p in positions]
        full = (1 << len(order))-1
        first = (1 << n)-1
        low_words = balanced = 0
        # Every cyclic word is determined by switch positions and its initial bit.
        for k in (0, 2, 4):
            for switches in combinations(range(len(order)), k):
                z = 0
                for start in switches:
                    z ^= full ^ ((1 << start)-1)
                for word in (z, z ^ full):
                    if all((word & m).bit_count() % 2 == 0 for m in masks):
                        assert walls(word, len(order)) == k
                        low_words += 1
                        balanced += n <= 3*(word & first).bit_count() <= 2*n
        edges = host_edges(order)
        cuts = []
        if n <= 12:
            for s in range(1, 1 << (n-1)):
                size = s.bit_count()
                if n <= 3*size <= 2*n:
                    cut = sum(w for (a, b), w in edges.items() if (s >> a ^ s >> b) & 1)
                    cuts.append(cut)
        results.append((n, low_words, balanced, min(cuts) if cuts else None))
    large = layout(512, 9123)
    fixed, swaps = simplify_laps(large)
    assert sorted(fixed) == list(range(len(fixed))) and max(host_edges(fixed).values()) == 1
    assert len(host_edges(fixed)) == 3*512 and distinct_nearby(fixed)
    for i, mark in enumerate(fixed):
        assert PATTERNS[(mark//3) % 4][i//512] == i % 2
    return results, swaps


def exact_constants():
    # e < 3, h=1/256 and k/n <= 1/2 in the all-sets expansion bound.
    h = F(1, 256)
    assert (3*(1+h)**3)**256 * 9*256 * F(1, 2)**511 < F(4, 5)**256
    assert F(1, 4)*F(3, 4)**3 < F(1, 2)**3
    assert 3*384 < 2**11 and (F(11, 128) < F(1, 4))
    assert F(1, 128)+F(1, 12)+F(1, 32) < F(1, 6)
    assert 3*128*3 < 2**11 and 36*3 < 2**7


def four_word_controls():
    rng = Random(1458)
    results = []
    t = F(1, 1 << 256)
    for n, seed in [(4, s) for s in range(8)] + [(12, 183), (32, 203), (64, 235)]:
        order = layout(n, seed)
        mask = (1 << len(order))-1
        modes = [mask ^ planted_word(order, values)[0] for values in PATTERNS]
        score, _ = private_weight(order)
        weights = [score(h) for h in modes]
        assert [F(w, weights[0]) for w in weights] == planted_weight_ratios(order)
        assert min(weights)/F(sum(weights)) >= t/(2*(1+F(16, 3)*t))
        assert all(planted_heat_bath(order, h, rng) in modes for h in modes)
        assert planted_heat_bath(order, 0, rng) == 0
        results.append(len(set(weights)))
    assert 3 in results
    return results


if __name__ == "__main__":
    exact_constants()
    print("Raw wall-loss identities, private scores and certified conductance log floors", literal_and_flow())
    print("Triangles, short feasible words, balanced short words, minimum balanced cut and large switches",
          wall_and_expansion_controls())
    print("Four-word heat baths with absolute native private weights", four_word_controls())
