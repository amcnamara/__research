"""Replay the cyclic return, signed interference, thermal atoms and whole-word read caps."""

from fractions import Fraction as F
from itertools import product
from math import prod
from random import Random

from check_sat_loss_at_five_row_junctions import literal_masks, loss, print_native
from microscopic_output_from_signed_row_queries import anchor_flip, native_packet, signs
from signed_row_covers_on_a_loose_clause_cycle import named_word, schedule
from translated_faces_on_a_loose_cycle import (
    ExactRowEmulator, LooseFaceSampler, ProjectedFace, forced_sites, interleave, split_word,
)


def signed_rows(reference, switch):
    n = len(reference)
    return tuple(r ^ (switch >> (2*i) & 1) ^ ((switch >> (2*((i+1)%n)) & 1) << 1)
                 ^ ((switch >> (2*i+1) & 1) << 2) for i, r in enumerate(reference))


def printed(reference, decorated):
    n = len(reference)
    names = [(2*i+1, 2*((i+1)%n)+1, 2*i+2) for i in range(n)]
    clauses = [tuple(-v if r >> j & 1 else v for j, v in enumerate(row))
               for r, row in zip(reference, names)]
    anchor, last, blocks = print_native(clauses, decorated)
    return anchor, last, [literal_masks(block) for block in blocks]


def prefix_checks(rng):
    count = 0
    for n in (3, 4, 5):
        size = 1 << (2*n)
        costs = [len(schedule(n, *split_word(m, n))) for m in range(size)]
        supports = range(size) if n == 3 else [size-1] + [rng.randrange(size) for _ in range(20)]
        for support in supports:
            h = tuple(support >> (2*i) & 3 for i in range(n))
            face = ProjectedFace(h, n//2)
            masks = [m for m in range(size) if m & support == m]
            prefixes = [(j, p) for j in range(2*n+1) for p in range(1 << j)] if n == 3 else [
                (j, rng.randrange(1 << j)) for j in range(2*n+1) for _ in range(3)]
            for width, prefix in prefixes:
                parity = rng.randrange(size)
                histogram = [0]*(n+1)
                for m in masks:
                    if m & ((1 << width)-1) == prefix:
                        histogram[costs[m]] += signs(m, parity)
                assert face.histogram(width, prefix, parity) == histogram
                count += 1
            assert face.return_probability == F(sum(costs[m] <= face.cap for m in masks), len(masks))
    assert ProjectedFace((3,)*3, 1).histogram() == [1, 18, 37, 8]
    return count


def query_checks(rng):
    atoms = 0
    n = 3
    for h in product(range(4), repeat=n):
        for cap in range(n+1):
            face = ProjectedFace(h, cap)
            reference = tuple(rng.randrange(8) for _ in h)
            switch, orientation = rng.randrange(64), rng.randrange(64)
            backend = ExactRowEmulator(signed_rows(reference, switch))
            face.measure(backend, orientation, reference, rng)
            assert backend.calls == cap
            assert all(phase == signs(m, switch ^ orientation) for m, phase in backend.phases.items())
            for word in range(64):
                amplitude = sum(v*signs(word, m) for m, v in backend.phases.items())
                probability = F(amplitude**2, 64*len(backend.phases))
                assert probability == face.error_probability(word ^ switch ^ orientation)
                if (word ^ switch ^ orientation) & face.support == 0:
                    assert probability == face.return_probability * F(1 << face.support.bit_count(), 64)
                atoms += 1
    return atoms


def physical_checks(decorated, rng):
    atoms = draws = scored = 0
    for n in (3, 4, 7):
        reference = tuple(rng.randrange(8) for _ in range(n))
        switch = rng.randrange(1 << (2*n))
        actual = signed_rows(reference, switch)
        anchor, last, blocks = printed(actual, decorated)
        sampler = LooseFaceSampler(reference, decorated, (n+1)//2)
        packet = native_packet(decorated)
        for _ in range(3):
            emulator = ExactRowEmulator(actual)
            word = sampler.draw(emulator, rng)
            assert word < 1 << last and emulator.calls == sampler.cap
            raw = word & ((1 << (2*n))-1)
            root = word >> (anchor-1) & 1
            width = 10+3*int(decorated)
            private = tuple((word >> (anchor+i*width) & ((1 << width)-1))
                            ^ (anchor_flip(decorated) if root else 0) for i in range(n))
            xs, ys = split_word(raw ^ switch ^ sampler.offset, n)
            for i, z in enumerate(private):
                corner = sampler.source.corner(i, xs >> i & 1, xs >> ((i+1)%n) & 1, ys >> i & 1)
                # Rounding-free ratios relative to the all-true row fix every native score.
                score = loss(blocks[i], word)
                true_raw = (7 ^ actual[i])
                names = [2*i, 2*((i+1)%n), 2*i+1]
                altered = word
                for j, pos in enumerate(names):
                    altered = (altered & ~(1 << pos)) | (true_raw >> j & 1) << pos
                reference_score = loss(blocks[i], altered)
                assert (packet.weights[z][corner] << (256*score)
                        == packet.weights[z][7] << (256*reference_score))
                scored += 1
            draws += 1
        if n > 4:
            continue
        size = 1 << (2*n)
        for _ in range(3):
            private = tuple(rng.randrange(len(packet.weights)) for _ in range(n))
            root = rng.randrange(2)
            forced = forced_sites(private, sampler.twists, decorated)
            face = ProjectedFace(forced, sampler.cap)
            weights = []
            energies = []
            for word in range(size):
                xs, ys = split_word(word ^ switch ^ sampler.offset, n)
                weights.append(prod(packet.weights[z][sampler.source.corner(
                    i, xs >> i & 1, xs >> ((i+1)%n) & 1, ys >> i & 1)]
                                    for i, z in enumerate(private)))
                named = named_word(*split_word(word, n), private, root, decorated)
                energies.append(sum(loss(block, named) for block in blocks))
            assert len({w << (256*e) for w, e in zip(weights, energies)}) == 1
            errors = [face.error_probability(word) for word in range(size)]
            assert sum(errors) == 1
            # The reference raw orientation has exactly the switched target weights after the batch.
            # Each raw word thus acts as the center of a translated error distribution.
            probs = [sum(F(w)*errors[word ^ orientation] for orientation, w in enumerate(weights))
                     for word in range(size)]
            assert sum(probs) == sum(weights)
            assert all(q >= face.return_probability*p for q, p in zip(probs, weights))
            atoms += size
    return atoms, draws, scored


if __name__ == "__main__":
    rng = Random(827)
    print("exact signed prefix histograms", prefix_checks(rng), flush=True)
    print("signed cap-projected output probabilities", query_checks(rng), flush=True)
    for decorated in (False, True):
        print("decorated, native thermal atoms, complete draws, scored private packets",
              decorated, physical_checks(decorated, rng), flush=True)
