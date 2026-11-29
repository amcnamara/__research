"""Test nine strict batches on actual signed inputs and a complete typed packet allocation."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import log, prod
from random import Random

from batching_strict_moves_from_an_odd_vote import BOUNDARIES, StrictBatches
from signed_literal_votes_on_matching_error_sources import MajorityParityRepair, balanced_layer_corner
from spectral_repair_on_unsubdivided_vote_layers import balanced_rows, pair_kernel_candidates
from spectral_starts_on_switched_matching_sources import SignedPairStart


def interval_checks():
    degree = 1536 * 128**2
    margins = []
    states = 0
    for first, last in zip(BOUNDARIES, BOUNDARIES[1:]):
        t, end = F(first,1000), F(last,1000)
        masses = (t, end-t, 1-end)
        exact = F(0)
        for a, b in product(range(2), repeat=2):
            weight = F(33 if a == b else 31,128)
            for i, j in product(range(3), repeat=2):
                # A wrong neighbor in the current batch can have either value.
                bits = lambda wrong, bucket: ({0} if not wrong or bucket == 0
                                               else ({0,1} if bucket == 1 else {1}))
                definite = all(x == y for x, y in product(bits(a,i), bits(b,j)))
                exact += weight * masses[i] * masses[j] * definite
                states += 1
        formula = (33 * (1 + t*t + (1-end)**2) + 62*t) / 128
        assert exact == formula
        margins.append(exact-F(1,2))
    assert min(margins) == F(32817, 32000000) > F(1,1000)
    assert 2*(F(1,1000)-F(1,degree))**2 > F(1,510000)
    assert degree / 510000 > 1 + 2 * log(2*degree+1)
    assert (1-F(33,100)**3+F(67,100)**3/32)/2 + F(1,4800)+F(1,degree) < F(48849,100000)
    assert (log(3)/2 - 1.5*log(1.5) + .5 - 1.5*log(1-1/(2*degree+1)**2)) < .442
    return states, min(margins)


def native_schedules():
    traces = resamples = rows_checked = 0
    for n in (4, 8):
        rows, marks = balanced_rows(n, 1, 319, matching=True)
        switch = Random(912+n).getrandbits(3*n)
        signed = [tuple(-v if switch >> (abs(v)-1) & 1 else v for v in row) for row in rows]
        model = SignedPairStart(signed, Random(71))
        target = switch
        if n == 8:
            dimensions, candidates = pair_kernel_candidates(model)
            assert dimensions == (2,2,2)
            (target,) = [w for w in candidates if model.repair.ordinary_loss(w) == 0]
            assert target == switch
        start = model.vote ^ ((1 << n)-1)
        planner = StrictBatches(model.repair, start, target)
        for seed in (71,72,73,74):
            colors, count = planner.find(Random(seed), max_resamples=2000)
            assert colors is not None
            resamples += count
            for within in (94,95,96):
                previous = len(rows)+1
                for word, energy in planner.follow(colors, Random(within)):
                    measured = sum((sum((word >> (abs(v)-1)) & 1 for v in row)
                                     + sum(v<0 for v in row)) % 2 == 0 for row in signed)
                    assert energy == measured < previous
                    previous = energy
                    rows_checked += len(rows)
                assert word == target and energy == len(marks)
                assert all(any(((word >> (abs(v)-1)) & 1) != int(v < 0) for v in row)
                           for row in signed)
                traces += 1
    return traces, resamples, rows_checked


def low_degree_caps():
    results = []
    for n in (16,32,64):
        rows, _ = balanced_rows(n, 1, 319, matching=True)
        repair = MajorityParityRepair(rows)
        start = repair.literal_vote(Random(71)) ^ ((1 << n)-1)
        colors, count = StrictBatches(repair, start, 0).find(Random(71), max_resamples=1000)
        assert colors is None and count == 1000
        results.append((n, count))
    return results


def complete_packet_path():
    # q^2 offsets, twelve per original layer, repeated at every layer rank.
    q = 256
    packets = 128**2
    degree = 1536 * packets
    copies = 12 * packets // q**2
    assert copies*q**2 == 12*packets
    n = 2*q
    total = degree*n
    corners = Counter()
    patterns = Counter()
    for layer in range(64):
        parity = int(layer >= 33)
        mask = balanced_layer_corner(parity, layer-33*parity)
        for pattern in range(8):
            if pattern.bit_count()%2 == parity:
                corners[pattern, pattern ^ mask] += copies
                patterns[pattern] += copies
    assert sum(patterns.values())*q**3 == total
    style = (1,0,0)
    ends = [round(q * x/1000) for x in BOUNDARIES]
    lower = min(F(33*(q*q+a*a+(q-b)**2)+62*a*q,128*q*q)
                for a,b in zip(ends,ends[1:]))
    assert (lower-F(1,2))*degree-1 == 12023

    # One matching row on the diagonal of 000 and 111 at each index.
    marks = [(tuple(shore*n + bit*q + i for shore in range(3)), old)
             for bit,old in ((0,1), (1,7)) for i in range(q)]
    assert len({v for row,_ in marks for v in row}) == 3*n
    subtypes = [(j, u) for j in range(3) for u in range(2)]
    groups = {(j,u): list(range(j*n+u*q, j*n+(u+1)*q)) for j,u in subtypes}
    occupied = {v for (j,u), group in groups.items() if u^style[j] for v in group}
    batches = [[groups[j,1^style[j]][i] for j in range(3) for i in range(a,b)]
               for a,b in zip(ends,ends[1:])]

    def losses():
        counts = {(j,u): sum(v in occupied for v in group) for (j,u), group in groups.items()}
        vloss = ploss = 0
        for h in range(8):
            for bits in range(8):
                hits = []
                for j in range(3):
                    one = counts[j,(h>>j)&1]
                    hits.append(one if (bits>>j)&1 else q-one)
                combinations = prod(hits)
                vloss += corners[h,bits] * combinations
                if bits.bit_count()%2:
                    ploss += patterns[h]*combinations
        for row, old in marks:
            bits = sum((v in occupied) << j for j,v in enumerate(row))
            ploss += 1-2*(bits.bit_count()%2)
            vloss += int(bits==3) - int(bits==old)
        return ploss, vloss

    energy, ordinary = losses()
    assert 32*ordinary >= 3*total
    first_pass = None
    moves = 0
    for b, batch in enumerate(batches):
        Random(378+b).shuffle(batch)
        for v in batch:
            occupied.remove(v)
            after, ordinary = losses()
            assert energy-after >= 2*12023
            energy = after
            moves += 1
            if first_pass is None and 32*ordinary < 3*total:
                first_pass = moves
    assert not occupied and energy == n and ordinary == 0 and first_pass is not None
    return total, moves, int(first_pass), int((lower-F(1,2))*degree-1)


if __name__ == "__main__":
    print("neighbor cases and minimum definite-error margin", interval_checks(), flush=True)
    print("full literal traces, resamplings and measured parity predicates", native_schedules(), flush=True)
    print("low-degree capped label searches", low_degree_caps(), flush=True)
    print("complete packet rows, strict moves, first original pass, worst single-site margin",
          complete_packet_path(), flush=True)
