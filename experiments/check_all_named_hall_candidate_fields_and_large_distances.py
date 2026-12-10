"""Audit full-coordinate lookup, exact distances, and both thresholds at the growing scale."""

from hashlib import sha256
from itertools import accumulate, product
from random import Random

from addressing_every_field_of_a_public_hall_candidate import CandidateBits
from check_all_hall_choices_and_clean_midpoint_fields import orbit_partition
from check_succinct_reversible_clocks_and_modified_matching_rows import quantified_truth, truth_cnf
from clique_permissions_on_a_three_occurrence_cover import CliqueNetwork
from fixed_candidate_distances_on_succinct_hall_boards import (
    DistanceBoard, candidate_selection, distance_by_prefixes,
)
from random_access_five_lane_hall_words import word_size
from width_three_consequences_of_numbered_clique_panels import public_host


def inputs(side, rng):
    vertices = 2*side+2
    selected = set(rng.sample(range(vertices), side+1))
    return bytearray(int(i in selected) for i in range(vertices))


def all_fields():
    rng = Random(200195)
    total = samples = 0
    for side in (2, 3, 4):
        host = public_host(2*side+2)
        first = inputs(side, rng)
        prefix = list(accumulate(first, initial=0))
        oracle = CandidateBits(side, prefix.__getitem__)
        actual = host.lift({i+1 for i, value in enumerate(first) if value})
        actual.extend(bytes(3*len(host.permissions)))
        assert len(actual)-1 == word_size(side)
        assert all(oracle.bit(i) == actual[i] for i in range(1, len(actual)))
        total += len(actual)-1
        for _ in range(8):
            other = inputs(side, rng)
            second = host.lift({i+1 for i, val in enumerate(other) if val})
            second.extend(bytes(3*len(host.permissions)))
            assert distance_by_prefixes(first, other) == sum(x != y for x, y in zip(actual, second))
            samples += 1
    print("Every named candidate site and fully lifted distance pairs", total, samples, flush=True)


def boundaries():
    rng = Random(581)
    tests = 0
    for side in range(2, 18):
        V = 2*side+2
        network = CliqueNetwork(V, side+1)
        for _ in range(32):
            u, v = (inputs(side, rng) for _ in (0, 1))
            a, b = (network.evaluate({i+1 for i, x in enumerate(w) if x}) for w in (u, v))
            score = sum(a[abs(lit)] != b[abs(lit)] for row in network.rows for lit in row)
            h = sum(x != y for x, y in zip(u, v))
            k = h//2
            edge_score = sum(a[abs(lit)] != b[abs(lit)]
                             for row in network.rows[:3*len(network.edges)] for lit in row)
            assert edge_score == k*(10*V-10*k-4)
            assert score <= (33*V-45)*h
            assert 180*score == distance_by_prefixes(u, v)
            tests += 1
    print("Independent logical row-occurrence prices and sorter bounds", tests, flush=True)


def known_orbits():
    formulas = 0
    for depth in range(3):
        for prefix in product("AE", repeat=depth):
            for mask in range(1 << (1 << depth)):
                source = DistanceBoard("".join(prefix), truth_cnf(depth, mask))
                truth = quantified_truth("".join(prefix), mask)
                old = source.original
                clean = 0
                for _ in range(old.half):
                    clean = old.successor(clean)
                assert clean == (source.t if truth else source.s)
                assert source.successor(source.t) == (source.t ^ (1 << (2*depth+1)))
                n, M = source.side, source.padding
                assert 300*36*M*(2*n+1) > word_size(n)
                assert 12*180*M*(10*n+6) > word_size(n)
                assert 25000*180*(33*(2*n+2)-45)*2*old.side < word_size(n)
                formulas += 1
    huge = DistanceBoard("AE"*48, ((1, -96),))
    physical = CandidateBits(huge.side, huge.candidate_prefix)
    sites = word_size(huge.side)
    m = physical.port_rows
    rng = Random(156)
    probes = [1, 18*m, 18*m+1, 30*m, 30*m+1, sites]
    probes.extend(rng.randrange(1, sites+1) for _ in range(10000))
    digest = sha256(bytes(physical.bit(i) for i in probes)).hexdigest()
    print("Both quantified orientations, large site-index bits and local probes", formulas,
          sites.bit_length(), len(probes), digest, flush=True)


def growing_base():
    for truth in (False, True):
        board = DistanceBoard("", () if truth else ((),), spare_pair=True)
        o, n = board.original, board.side
        cycles = orbit_partition([o.successor(i) for i in range(o.side)])
        positive = next(c for c in cycles if board.t in c)
        negative = next(c for c in cycles if board.s in c)
        neutral = [c for c in cycles if c != positive and c != negative]
        assert len(neutral) == 1 and (0 in positive) == truth
        fixed = candidate_selection(board)
        distances = []
        for mask in range(1 << len(neutral)):
            selected = set(positive)
            for j, cycle in enumerate(neutral):
                if mask >> j & 1:
                    selected |= cycle
            membership = bytearray(i in selected for i in range(o.side))
            membership += bytes([0 in selected])*board.padding
            left = bytearray(membership)
            left[board.s] = 1
            paired = left+membership.translate(bytes.maketrans(b"\x00\x01", b"\x01\x00"))+bytes(2)
            assert sum(paired) == n+1
            distances.append(distance_by_prefixes(fixed, paired))
        size = word_size(n)
        if truth:
            assert min(distances)*12 > size
        else:
            assert max(distances)*25000 < size
        print("Full-scale truth, side, physical sites and every distance", truth, n, size,
              sorted(distances), flush=True)


if __name__ == "__main__":
    all_fields()
    boundaries()
    known_orbits()
    growing_base()
