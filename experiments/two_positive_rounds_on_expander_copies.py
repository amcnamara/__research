"""Exact failure counts for two strictly positive rounds on the expander-copy path."""

from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations, product
from math import prod
from random import Random

from check_affine_xor_path_evidence import direct_loss
from flat_identification import gf2_solve
from soft_matching_expander_first_edge import (
    BASE, INVERSE_ORDER, RHS, ROWS, TERMINALS, Encoder, breaks, distance,
    guard, make_cloud, positions, printed,
)
from soft_matching_first_path_parity import sources


COLUMNS = [gf2_solve(ROWS, [int(i == j) for j in range(42)]) for i in range(42)]
PIN_MASK = 7 << 18
NORMAL = sum(bit << j for j, bit in enumerate(RHS))


def local_coordinates(block):
    word = sum(block[printed(i)] << i for i in range(42))
    return NORMAL ^ sum(((word & row).bit_count() % 2) << i for i, row in enumerate(ROWS))


def from_coordinates(coords):
    word = BASE
    for j in positions(coords):
        word ^= COLUMNS[j]
    return bytes(word >> j & 1 for j in INVERSE_ORDER)


def flag_counts(flags):
    triples = sum(bool(flags & (3 << (2*i))) for i in range(7))
    checks = ((flags >> 14) & 15).bit_count()
    pairs = (flags >> 21).bit_count()
    return triples, checks, pairs


@dataclass
class HalfCloud:
    bags: list
    edges: list
    sites: list
    offsets: list
    terminal: int

    def cost_twice(self, spins):
        return sum(weight for u, v, weight in self.edges if spins[u] != spins[v])

    def component(self, spins):
        neighbors = [[] for _ in spins]
        for u, v, _ in self.edges:
            neighbors[u].append(v)
            neighbors[v].append(u)
        chosen, stack = {self.terminal}, [self.terminal]
        while stack:
            for u in neighbors[stack.pop()]:
                if u not in chosen and spins[u] == spins[self.terminal]:
                    chosen.add(u)
                    stack.append(u)
        return chosen


def split_cloud(cloud, start, occurrences):
    bags = [[] for _ in range(cloud.size)]
    sites, offsets, edges = [], [], []
    for i, (u, v) in enumerate(cloud.edges):
        bags[u].append(2*i)
        bags[v].append(2*i+1)
        sites.extend((start+2*i, start+2*i+1))
        offsets.extend([int(2*i >= len(cloud.edges))]*2)
        edges.append((2*i, 2*i+1, 2))
    first = len(sites)
    for node, (site, offset) in zip(cloud.terminals, occurrences):
        bags[node].append(len(sites))
        sites.append(site)
        offsets.append(offset)
    for bag in bags:
        assert len(bag) in (2, 3)
        weight = 2 if len(bag) == 2 else 1
        edges.extend((u, v, weight) for u, v in combinations(bag, 2))
    return HalfCloud(bags, edges, sites, offsets, first)


def signed_clouds(encoder):
    return {v: split_cloud(cloud, encoder.start[v], encoder.occurrences[v])
            for v, cloud in encoder.clouds.items()}


def pack(encoder, clouds, phases, flags, padding):
    word = bytearray(encoder.length)
    for var, cloud in clouds.items():
        for site, offset, spin in zip(cloud.sites, cloud.offsets, phases[var]):
            word[site] = offset ^ spin
    for j, f in enumerate(flags):
        base = 42*j
        pins = sum(word[base+site] << i for i, site in enumerate(TERMINALS))
        assert not (f & PIN_MASK)
        word[base:base+42] = from_coordinates(f | (pins << 18))
    word[encoder.padding:] = padding
    return word


def unpack(encoder, clouds, word):
    phases = {v: [word[site] ^ offset for site, offset in zip(g.sites, g.offsets)]
              for v, g in clouds.items()}
    flags = [local_coordinates(word[42*j:42*j+42]) & ~PIN_MASK for j in range(len(encoder.clauses))]
    return phases, flags, word[encoder.padding:]


def table_failures(encoder, word):
    return sum(sum(word[site] << j for j, site in enumerate(sites)) not in allowed
               for sites, allowed in encoder.tables)


def pad_cost(padding):
    return (breaks(padding)+sum(a == b for a, b in zip(padding[::4], padding[2::4]))
            + sum(a == b for a, b in zip(padding[1::4], padding[3::4])))


def local_tests(rng):
    groups = Counter()
    for i in range(7):
        a, b = COLUMNS[2*i:2*i+2]
        groups.update(v.bit_count() for v in (a, b, a ^ b))
    assert groups == {2: 6, 16: 3, 20: 6, 22: 6}
    assert [v.bit_count() for v in COLUMNS[14:18]] == [24, 18, 18, 18]
    assert [v.bit_count() for v in COLUMNS[18:21]] == [24]*3
    assert max(v.bit_count() for v in COLUMNS[21:]) == 23
    for _ in range(1000):
        coords = rng.getrandbits(42)
        word = from_coordinates(coords)
        assert local_coordinates(word) == coords
        native_triples = sum(len({word[printed(6*i+j)] for j in (0, 2, 4)}) > 1 for i in range(7))
        native_checks = sum(sum(word[printed(j)] for j in positions(mask)) % 2 == 0
                            for mask in ROWS[14:18])
        assert flag_counts(coords) == (native_triples, native_checks, breaks(word))
    for n in (2, 3):
        for offsets, word in product(product(range(2), repeat=n), repeat=2):
            bits = [v ^ s for v, s in zip(word, offsets)]
            cost = sum(a != b for a, b in combinations(bits, 2))
            assert cost*(2 if n == 2 else 1) == 2*(len(set(bits)) > 1)
    return groups


def cut_tests(rng):
    tests = 0
    for d in (1, 2, 4, 5, 9, 17, 35):
        original = make_cloud(d)
        cloud = split_cloud(original, d, [(i, i % 2) for i in range(d)])
        n = len(cloud.sites)
        assert len(set(cloud.sites)) == n
        assert max(Counter(x for a, b, _ in cloud.edges for x in (a, b)).values()) <= 3
        masks = [rng.getrandbits(n) for _ in range(80)]
        if d == 1:
            masks.extend(sum(1 << i for i in subset) for k in range(4)
                         for subset in combinations(range(n), k))
            masks.extend(sum(1 << i for k, bag in enumerate(cloud.bags) if word >> k & 1
                             for i in bag) for word in range(1 << len(cloud.bags)))
        for mask in masks:
            phase = [mask >> i & 1 for i in range(n)]
            sizes = [sum(phase[i] for i in bag) for bag in cloud.bags]
            full = sum(s == len(bag) for s, bag in zip(sizes, cloud.bags))
            empty = sizes.count(0)
            partial = len(sizes)-full-empty
            twice = cloud.cost_twice(phase)
            assert twice % 2 == 0 and 2*partial <= twice
            assert 2*min(full, empty) <= 130*(twice+6*partial)
            assert 2*min(sum(phase), n-sum(phase)) <= 1563*twice
            tests += 1
    return tests


def printed_tests(rng):
    totals = Counter()
    for groups, no in product((4, 8), (False, True)):
        clauses, switch = guard(sources(groups, no))
        enc = Encoder(clauses)
        clouds = signed_clouds(enc)
        root = clouds[switch].terminal
        assert clouds[switch].sites[root] == 0 and clouds[switch].offsets[root] == 1
        edge_count = sum(len(g.edges) for g in enc.clouds.values())
        for trial in range(12):
            random_word = bytearray(rng.randrange(2) for _ in range(enc.length))
            phases, flags, padding = unpack(enc, clouds, random_word)
            assert pack(enc, clouds, phases, flags, padding) == random_word
            # Include sparse backgrounds and dense violations, including unconstrained pad words.
            if trial % 2:
                for v in clouds:
                    reference = rng.randrange(2)
                    phases[v] = [reference ^ (rng.randrange(8) == 0) for _ in phases[v]]
                if trial % 4 == 1:
                    flags = [0]*len(clauses)
            phase = phases[switch]
            if 2*sum(phase) > len(phase):
                phase[:] = [1-x for x in phase]
            phase[root] = 1
            if 2*sum(phase) > len(phase):
                phase[next(i for i, x in enumerate(phase) if i != root and x)] = 0
            if trial % 3 and 2*sum(phase) < len(phase):
                phase[:] = [1-x for x in phase]
            majorities = {v: int(2*sum(bits) > len(bits)) for v, bits in phases.items()}
            assert phase[root] != majorities[switch]
            word = pack(enc, clouds, phases, flags, padding)
            actual = breaks(word)+table_failures(enc, word)
            cloud_cost2 = sum(g.cost_twice(phases[v]) for v, g in clouds.items())
            counts = list(map(flag_counts, flags))
            local = sum(sum(x) for x in counts)
            assert 2*actual == cloud_cost2+2*(local+pad_cost(padding))
            minority = sum(sum(x != majorities[v] for x in bits) for v, bits in phases.items())
            assert 2*minority <= 1563*cloud_cost2
            coherent = {v: [majorities[v]]*len(bits) for v, bits in phases.items()}
            rounded = pack(enc, clouds, coherent, [0]*len(flags), padding)
            assert breaks(rounded)+table_failures(enc, rounded) == pad_cost(padding)
            assert sum(rounded) == 18*len(clauses)+24*direct_loss(clauses, majorities)+edge_count+sum(padding)
            edits = sum(22*v+24*c+23*m for v, c, m in counts)
            assert distance(rounded, word) <= 24*minority+edits
            component = clouds[switch].component(phase)
            healed = {**phases, switch: phase.copy()}
            for i in component:
                healed[switch][i] ^= 1
            image = pack(enc, clouds, healed, flags, padding)
            image_cost = breaks(image)+table_failures(enc, image)
            cut = sum(w for a, b, w in clouds[switch].edges if (a in component) != (b in component))
            assert 2*(actual-image_cost) == cut and 2*len(component) <= 1563*cut
            assert distance(word, image) <= 24*len(component) and image[0] != word[0]
            assert image[0] == 1-majorities[switch]
            # With both rounds positive even a single parity flip is a legal involution.
            word[0] ^= 1
            assert abs(breaks(word)+table_failures(enc, word)-actual) <= 2
            totals['full repairs'] += 1
            totals['printed table evaluations'] += 4*len(enc.tables)
            totals['root component vertices'] += len(component)
    return totals


def positive_table_tests():
    # Soft weights multiply the literal marked likelihood before normalizing a block.
    outputs = ((2, 3), (7, 1), (1, 4), (6, 3), (2, 11), (4, 3))
    parity = [(a*c+b*d, a*d+b*c) for (a, b), (c, d) in zip(outputs[::2], outputs[1::2])]
    tests = 0
    for mask, eta in product(range(256), (Fraction(1, 3), Fraction(7, 11))):
        def weight(bits):
            pattern = sum(b << j for j, b in enumerate(bits))
            return 1 if mask >> pattern & 1 else eta
        direct = sum(weight([v[0]^v[1], v[2]^v[3], v[4]^v[5]])*
                     prod(pair[b] for pair, b in zip(outputs, v)) for v in product(range(2), repeat=6))
        block = sum(weight(z)*prod(pair[b] for pair, b in zip(parity, z))
                    for z in product(range(2), repeat=3))
        assert direct == block
        tests += 1
    for eta in (Fraction(1, 3), Fraction(1, 2**43), Fraction(1)):
        ratios = {eta**(a1+b1-a0-b0) for a0, a1, b0, b1 in product(range(2), repeat=4)}
        assert min(ratios) == eta**2 and max(ratios) == eta**-2
    # exp(1/500) <= 1/(1-1/500), and 2^-89*(2^-43)^-2 = 1/8.
    assert Fraction(500, 499*8) < Fraction(1, 3)
    return tests


if __name__ == "__main__":
    rng = Random(75529)
    assert Fraction(2*349*65, 32*2**20) < Fraction(1, 100)
    print(f"Grouped variable-triple edit histogram {dict(sorted(local_tests(rng).items()))}.")
    print(f"{cut_tests(rng)} weighted half-spin cuts checked.")
    print(dict(printed_tests(rng)))
    print(f"{positive_table_tests()} positive table sums compared to explicit output words.")
