"""Replay sparse marginals, complete atoms and the physical likelihood experiment."""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import prod
from random import Random

from check_sat_loss_at_five_row_junctions import print_native
from check_succinct_signed_packets_for_circuit_acceptance import passes
from local_views_of_succinct_packet_rings import (
    LazyWord, LocalGibbs, half_power_test, multiply, pinned_private_mass, sufficient_copies,
)
from succinct_signed_packets_for_circuit_acceptance import PacketRing, factors


MODES = ("raw", "bare", "decorated")
COLD = Fraction(1, 1 << 256)


def full_transfer(law, pins):
    """Read every signed row of the finite ring and contract all cells without sparse grouping."""
    ring = law.ring
    root = ring.sites + 1
    fixed = {}
    for site, bit in pins.items():
        if site > root:
            home, port = divmod(site - root - 1, law.private)
            mask, value = fixed.get(home, (0, 0))
            fixed[home] = mask | 1 << port, value | bit << port
    result = Fraction()
    for anchor in ((0, 1) if law.private else (0,)):
        if root in pins and pins[root] != anchor:
            continue
        transfer = [[1, 0], [0, 1]]
        for cell in range(ring.cells):
            local = [[0, 0], [0, 0]]
            source = [ring.source_row(16 * cell + j) for j in range(16)]
            for u, v, w, e, successor in product(range(2), repeat=5):
                site = 4 * cell + 1
                assignment = {site: u, site+1: v, site+2: w, site+3: e,
                              4 * ((cell+1) % ring.cells)+1: successor}
                if any(pins.get(index, bit) != bit for index, bit in assignment.items()):
                    continue
                mass = Fraction(1)
                for slot, row in enumerate(source):
                    truth = sum((assignment[abs(lit)] ^ (lit < 0)) << j for j, lit in enumerate(row))
                    home = 16 * cell + slot
                    if home in fixed:
                        mass *= pinned_private_mass(law.mode, truth, anchor, *fixed[home], law.activity)
                    else:
                        mass *= law.weights[truth]
                local[u][successor] += mass
            transfer = multiply(transfer, local)
        result += transfer[0][0] + transfer[1][1]
    return result


def finite_evidence(stats):
    rng = Random(5632)
    for mode in MODES:
        for m in (0, 1):
            ring = PacketRing(m, lambda y: y & 1)
            law = LocalGibbs(ring, mode, Fraction(1, 2))
            full_mass = full_transfer(law, {})
            assert law.evidence({}) == 1
            cases = [{rng.randint(1, law.total): rng.randrange(2) for _ in range(b)} for b in range(1, 13)]
            if law.private:
                first = ring.sites + 2
                def bridge_site(i):
                    return first + (16 * i + 9) * law.private + 1
                for cells in ([0], [ring.cells-1, 0], range(0, ring.cells, 2), range(ring.cells)):
                    cases.append({bridge_site(i): i % 2 for i in cells})
                cases.append({ring.sites+1: 1, bridge_site(ring.cells-1): 0, 1: 0})
            for evidence in cases:
                mass = law.evidence(evidence)
                assert mass == full_transfer(law, evidence) / full_mass
                site = next(i for i in range(1, law.total+1) if i not in evidence)
                assert mass == sum(law.evidence({**evidence, site: bit}) for bit in (0, 1))
                stats["sparse marginals against complete signed cycle transfers"] += 1

        ring = PacketRing(0, lambda y: False)
        law = LocalGibbs(ring, mode, Fraction(1, 2))
        source = [ring.source_row(j) for j in range(ring.rows)]
        rows = source if mode == "raw" else sum(print_native(source, mode == "decorated")[2], [])
        partition = full_transfer(law, {})
        for full in (0, (1 << law.total)-1, rng.getrandbits(law.total)):
            loss = sum(not passes(row, full) for row in rows)
            pins = {i: (full >> (i-1)) & 1 for i in range(1, law.total+1)}
            assert law.evidence(pins) == law.activity**loss / partition
            stats["literal rows tested on complete pinned atoms"] += len(rows)


def huge_addresses(stats):
    rng = Random(1325)
    for m in (97, 512):
        calls = []
        def accept(y):
            calls.append(y)
            return y.bit_count() % 3 == 1
        ring = PacketRing(m, accept)
        for mode in MODES:
            law = LocalGibbs(ring, mode, COLD)
            word = LazyWord(law, rng)
            for j in range(16):
                site = rng.randrange(1, law.total + 1)
                if j and j % 4 == 0:
                    # The next address depends on the value of a previous randomly chosen site.
                    site = 1 + (site + (1 << (m//2)) * word.bit(previous)) % law.total
                before = len(calls)
                bit = word.bit(site)
                assert word.bit(site) == bit and word.mass == law.evidence(word.pins)
                assert len(calls)-before <= 8 * len(word.pins)
                assert 0 < word.mass <= 1
                previous = site
                stats["adaptive cold binary-address draws and exact transcript masses"] += 1
            assert law.evidence({4*ring.seeds+4: 0, 4*ring.seeds+8: 1}) == Fraction(1, 4)


def likelihood(stats):
    for mode in MODES:
        ring = PacketRing(0, lambda _: False)
        for activity in (Fraction(1, 2), COLD):
            law = LocalGibbs(ring, mode, activity)
            weights = law.weights
            _, ratio = factors(weights)
            if activity == COLD:
                assert 1-law.data[False][0] < Fraction(1, 1 << 250)
                for m in (0, 1, 16, 250, 500, 1000, 4096):
                    d = sufficient_copies(ratio, m)
                    assert ratio**(d-1) < (1 << (m+4)) <= ratio**d
                    stats["cold replication thresholds"] += 1
            for d in range(1, 4):
                records = []
                physical = Fraction()
                reflected = Fraction()
                active = Fraction()
                for zs in product(range(8), repeat=d):
                    accept = half_power_test(weights, zs)
                    odds = prod(weights[z ^ 1] / weights[z] for z in zs)
                    mass = prod(law.data[False][z] for z in zs)
                    records.append(mass)
                    assert accept + half_power_test(weights, (z ^ 1 for z in zs)) == 1
                    active += accept / 8**d
                    physical += accept * mass
                    reflected += min(odds, 1/odds) / 8**d
                assert active == Fraction(1, 2)
                assert physical == reflected / (2 * ratio**d)
                assert physical == sum(sorted(records)[:len(records)//2])
                stats["finite likelihood words sorted for exact optimum"] += len(records)

            # One physical word with four tag-three replicas in distinct cells.
            replicated = PacketRing(3, lambda address: address >> 2)
            finite = LocalGibbs(replicated, mode, activity)
            for y in (0, 1):
                for z1, z2 in product(range(8), repeat=2):
                    pins = {4*(3*replicated.seeds+4*y+j)+port+1: (z >> port) & 1
                            for j, z in enumerate((z1, z2)) for port in range(3)}
                    assert finite.evidence(pins) == law.data[bool(y)][z1] * law.data[bool(y)][z2]
                    stats["replicated physical two-triple probabilities"] += 1


def main():
    stats = Counter()
    finite_evidence(stats)
    huge_addresses(stats)
    likelihood(stats)
    for name, count in stats.items():
        print(count, name)


if __name__ == "__main__":
    main()
