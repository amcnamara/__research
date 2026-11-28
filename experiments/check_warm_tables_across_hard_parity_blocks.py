"""Exact conditional sums, mixed product-state endpoints and ties across a positive crossing round."""

from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import prod
from random import Random

from affine_physical_xor_path import local_interval
from check_affine_physical_xor_path import literal_weight
from check_fractional_matching_orientations import literal_masses, physical_fixture
from check_physical_gate_graph import body_fixture
from disjoint_xor_parity_blocks import host_bound
from joint_positive_path_heat_bath import PositiveRounds
from passive_packet_perfect_sample import weighted_index
from warm_tables_across_hard_parity_blocks import (
    HardRoundPath, coordinate_lines, endpoint_weights, from_hard_crossing_clauses, perfect_block_word, residual_weights,
)


def constants():
    rate = host_bound(1)
    one_zone = F(120, 2**96)+F(1008, 700*1024)
    physical = 12*one_zone/(1-8*rate)+2*F(3, 5)**121
    assert physical < F(1, 40)
    log_bound = F(1, 3)-F(1, 18)+F(1, 81)
    assert 3*log_bound+physical < F(9, 10) and 3*F(1, 99)+physical < F(3, 50)
    assert F(3, 4)**3*(1-F(3, 500))/8 > F(1, 20)
    assert 1/(1+1/(1-F(2, 500))) > F(49, 100)
    return float(physical)


def reference_cycles(rng):
    partitions = balances = runs = 0
    for blocks, eta in product((3, 4, 6, 8, 16, 32, 64, 256), (F(3, 4), F(99, 100))):
        normalizer = (1+eta)**blocks+(eta-1)**blocks
        assert normalizer/2**blocks <= (1-F(49, 100)*(1-eta))**(blocks//2)
        partitions += 1
        if blocks > 8:
            continue
        options = [(1 << (2*i), 2 << (2*i)) for i in range(blocks)]
        masks = [3 << (2*i) for i in range(blocks)]
        crossing = [((2*i+1, 2*((i+1) % blocks)), [(0, 0), (1, 1)]) for i in range(blocks)]
        layer = PositiveRounds(2*blocks, (crossing, ()), eta)
        words = [sum(z) for z in product(*options)]
        mass = {word: eta**layer.failures(word) for word in words}
        assert sum(mass.values()) == normalizer

        @lru_cache(maxsize=4*blocks)
        def choices(exterior, i):
            candidates = tuple(exterior | v for v in options[i])
            return candidates, tuple(mass[w] for w in candidates)

        def update(exterior, i, source):
            candidates, weights = choices(exterior, i)
            return candidates[weighted_index(weights, source)]

        for i in range(blocks):
            for word in words:
                if word & masks[i] != options[i][0]:
                    continue
                candidates, weights = choices(word & ~masks[i], i)
                permitted = layer.restricted_weights(word, (2*i, 2*i+1))
                assert weights[0]*permitted[0, 1] == weights[1]*permitted[1, 0]
                balances += 1
        native_weight = lambda w: mass[w]*eta.denominator**blocks
        z = perfect_block_word(0, options, masks, 2, 3*blocks, update, lambda w: int(native_weight(w)), rng)
        assert z in mass
        runs += 1
    return partitions, balances, runs


def exact_product_chain(radices, weights, steps):
    states = list(product(*(range(n) for n in radices)))
    index = {z: i for i, z in enumerate(states)}
    law = [F(1, len(states))]*len(states)
    for _ in range(steps):
        following = [F(0)]*len(states)
        for u, state in enumerate(states):
            for i, n in enumerate(radices):
                neighbors = [index[state[:i]+(b,)+state[i+1:]] for b in range(n)]
                total = sum(weights[v] for v in neighbors)
                for v in neighbors:
                    following[v] += law[u]*F(weights[v], total*len(radices))
        law = following
    return law


def mixed_domains(rng):
    comparisons = 0
    for count in range(1, 9):
        dims = (2, count, 3)
        levels = [19+(i*3 % 7) for i in range(prod(dims))]
        assert sum(map(len, coordinate_lines(dims))) == len(dims)*len(levels)
        for t in (1, 3):
            vector = endpoint_weights(levels, dims, t)
            law = exact_product_chain(dims, levels, t)
            assert [F(v, sum(vector)) for v in vector] == law
            if t == 3:
                res = residual_weights(levels, vector, 1)
                assert [F(r, sum(res)) for r in res] == [2*F(w, sum(levels))-p for w, p in zip(levels, law)]
            comparisons += len(levels)
    masks = (1, 6, 8)
    domains = ((0, 1), (0, 2, 4), (0, 8))
    seen = []

    def weight(word):
        seen.append(word)
        return 2+(word % 3)

    class Rare(Random):
        def getrandbits(self, n):
            if not seen and n == 50:
                return 0
            return super().getrandbits(n)

    def no_update(*args):
        raise AssertionError("ordinary step on forced enumeration")

    value = perfect_block_word(0, domains, masks, 3, 4, no_update, weight, Rare(rng.randrange(2**24)))
    assert seen == [sum(z) for z in product(*domains)] and value in seen
    return comparisons, len(seen)


def fixture_tables(edges):
    hard = [((edges[3], edges[1]), [(1, 0), (0, 1), (1, 1)]),
            ((edges[0], edges[2]), [(1, 0), (0, 1)])]
    crossing = [((edges[2], edges[3]), [(0, 0), (1, 1)]), ((edges[1], edges[0]), [(1, 0)])]
    return hard, crossing


def native(rng):
    body, rows = physical_fixture()
    raw = literal_masses(body, rows)
    hard, crossing = fixture_tables([(i, i+1) for i in range(4)])
    target = HardRoundPath(body, hard, crossing, F(99, 100), 2)
    domains = [tuple(sum(b << i for i, b in zip(sites, pattern)) for pattern in patterns)
               for sites, patterns in zip(target.blocks, target.patterns)]
    supported = {sum(z) for z in product(*domains)}
    assert all(target.exact_mass(word) == 0 for word in range(16) if word not in supported)
    exact = {word: raw[word]*target.rounds.eta**target.rounds.failures(word) for word in supported}
    sums = atom_checks = 0
    for i in range(2):
        sites, patterns = target.blocks[i], target.patterns[i]
        for exterior in domains[1-i]:
            stage = target.block_stage(exterior, sites, patterns)
            value = sum(exact[exterior | v] for v in domains[i])
            lo, hi = local_interval(stage, F(1, 16))
            assert lo <= value <= hi <= lo*F(17, 16)
            for pattern, v in zip(patterns, domains[i]):
                assert stage.weights[pattern]*raw[exterior | v] == exact[exterior | v]
                atom_checks += 1
            sums += 1
    try:
        target.draw_parities(rng, {0: 0, 2: 0})
    except ValueError:
        pass
    else:
        raise AssertionError("empty hard fiber accepted")
    for pins in ({}, {}, {0: 0}, {1: 1, 2: 1}):
        bits, colors = target.prepare_sampler(pins)(rng)
        work = tuple(tuple(bits[v] for v in ids) for ids in body.work_ids)
        word = sum((work[2*i][0] ^ work[2*i+1][0]) << i for i in range(4))
        assert word in supported and all((word >> i) & 1 == v for i, v in pins.items())
        stage = target.individual(word)
        h = tuple(bits[v] for v in body.parent_ids)
        completion = (bits[6],), work, colors
        assert stage.atom_weight(h, completion) == literal_weight(rows, stage.base, bits, colors) > 0
    return len(supported), sums, atom_checks, 4


def printed():
    repeated = [(j, j+1) for j in range(4) for _ in range(24)]
    rows, _, parents = body_fixture(5, repeated, None, 1, 1, 13843)
    hard, crossing = fixture_tables([tuple(reversed(parents[i:i+2])) for i in range(4)])
    path = from_hard_crossing_clauses(rows, 2, 31, hard, crossing, F(99, 100))
    assert len(path.edges) == 4 and tuple(map(len, path.patterns)) == (3, 2)
    return len(rows)


if __name__ == "__main__":
    rng = Random(57441)
    print("Mixed physical influence contribution", constants(), flush=True)
    print("Tied cycle partitions, balance pairs and sampler runs", reference_cycles(rng), flush=True)
    print("Mixed-radix endpoint comparisons and forced residual masses", mixed_domains(rng), flush=True)
    print("Literal supported words, clamped sums, local masses and complete draws", native(rng), flush=True)
    print("Relabeled 24-copy private rows", printed(), flush=True)
