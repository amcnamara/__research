"""Decode complete named words on both prism printers and score copies by their original literal rows."""

from hashlib import sha256
from random import Random

import numpy as np

from check_cover_probabilities_of_measured_sat_prisms import (
    cover, edge_specs, enumerate_edge, feature_word,
)
from check_few_field_draws_from_original_numbered_sat_stars import physical_pins
from joining_cyclic_planar_sat_piece_interfaces import NumberedCyclicSAT
from measuring_supported_affine_codes_on_planar_sat_ornaments import compile_matching
from planar_independent_sets_in_named_buffered_sat_reference_words import independent_set_print, triangle_rich_cubic
from repairing_measured_named_planar_sat_words import MeasuredNativeRepair


class RepeatedRows:
    """Associate each received microscopic row with its source triple through its own private names."""

    def __init__(self, case, repeats):
        native = case.native
        self.rows = np.asarray(native.printed, dtype='<i4')
        self.digest = sha256(self.rows.tobytes()).hexdigest()
        high = max(abs(v) for v in native.mapping.values())
        inverse = np.zeros(high + 1, dtype=np.int32)
        for source, received in native.mapping.items():
            inverse[abs(received)] = source
        self.sites = set(np.unique(np.abs(self.rows)).tolist())
        self.size = len(inverse)
        assert all(inverse[v] > 0 for v in self.sites)
        anchor = 1 + max(abs(lit) for row in native.source for lit in row)
        stride = 13 if native.decorated else 10
        copies = {v: (1 if mask & ~case.fiber.pinned == 0 else repeats)
                  for v, mask in zip(native.checks.pivots, native.rows, strict=True)}
        pivots = [next(v for v in map(abs, row) if v in copies) for row in native.source]
        by_triple = np.array([copies[v] for v in pivots], dtype=np.int32)
        seen = inverse[np.abs(self.rows)]
        triples = (seen.max(axis=1) - anchor - 1) // stride
        assert np.all(triples >= 0) and np.all((seen <= anchor) |
            (((seen - anchor - 1) // stride) == triples[:, None]))
        self.copies = by_triple[triples]
        self.pivots = sum(copies.values())
        assert sum(map(int, self.copies)) == self.pivots * 30 * (25 if native.decorated else 19)

    def price(self, word):
        assert word.keys() == self.sites
        bits = np.zeros(self.size, dtype=np.uint8)
        bits[np.fromiter(word, dtype=np.int32)] = np.fromiter(word.values(), dtype=np.uint8)
        assert np.all(bits <= 1)
        true = bits[np.abs(self.rows)] ^ (self.rows < 0)
        numbers = true.sum(axis=1)
        bad = numbers == 0
        costs = int(np.count_nonzero(bad)), int(self.copies[bad].sum())
        row = int(np.flatnonzero(numbers == 1)[0])
        only = int(np.flatnonzero(true[row])[0])
        edited = self.rows[row].copy()
        edited[only] *= -1
        assert not np.any(bits[np.abs(edited)] ^ (edited < 0))
        return costs


def signed_bundles(case):
    native = case.native
    groups = []
    for mask in case.masks[:len(case.graph)]:
        group = []
        while mask:
            low = mask & -mask
            v = native.sites[low.bit_length() - 1]
            group.append(native.mapping[v])
            mask ^= low
        assert len(group) == 30
        groups.append(group)
    assert len({abs(v) for group in groups for v in group}) == 30 * len(groups)
    return groups


def read_word(word, case, job, groups):
    spins = tuple((case.offsets[i] + sum(1 ^ word[abs(v)] ^ int(v < 0) for v in group)) % 2
                  for i, group in enumerate(groups))
    features = tuple(spins[a] ^ spins[b] for a, b in job.features)
    return sum(bit << i for i, bit in enumerate(spins)), features


def example_ground(job, y, table):
    graph = job.graph
    color = {0: 0}
    stack = [0]
    while stack:
        u = stack.pop()
        for v in graph[u]:
            if v not in color:
                color[v] = 1 ^ color[u]
                stack.append(v)
            assert color[v] != color[u]
    logical = sum(bit << i for i, bit in color.items())
    for i, ((u, v), kind, flag) in enumerate(edge_specs(job, y)):
        local = table[(color[u], color[v]), kind, flag][2]
        logical |= local << (len(graph) + 12 * i)
    return logical


def lift_uniformly(case, frame, logical, rng):
    """Choose fresh named bits and fix one parity pivot in each free bundle."""
    pinned = case.fiber.pinned
    named = (frame & pinned) | (rng.getrandbits(case.fiber.sites) & ~pinned)
    for v, mask in enumerate(case.masks[:len(case.graph)]):
        value = ((named & mask).bit_count() ^ case.offsets[v] ^ (logical >> v)) & 1
        if value:
            named ^= mask & -mask
    assert case.logical(named) == logical and (named & pinned) == (frame & pinned)
    return named


def physical(decorated):
    common = ((0, 2, 4), (0, 2, 5), (0, 3, 4))
    jobs = [compile_matching(2, common + (last,), 6) for last in ((1, 3, 5), (1, 2, 4))]
    graph = jobs[0].graph
    table = enumerate_edge(graph)
    rich, _ = triangle_rich_cubic(graph)
    case = independent_set_print(rich, decorated, repeats=1, seed=74511 + decorated)
    frame = case.frame(0, Random(64571))
    pins = physical_pins(case, frame)
    reader = NumberedCyclicSAT(case.native.printed)
    groups = signed_bundles(case)
    repeats = 2 * len(rich) + 31
    scoring = RepeatedRows(case, repeats)
    assert scoring.pivots == 389310
    print('layout, original clause digest, repeated rows', decorated, scoring.digest,
          int(scoring.copies.sum()), flush=True)
    for job, flipped in ((jobs[0], False), (jobs[1], False), (jobs[0], True)):
        measured = list(job.physical(case))
        first_element = next(i for i, (_, value) in enumerate(job.equations) if value == 1)
        if flipped:
            scope, rhs = measured[first_element]
            assert scope
            measured[first_element] = scope, 1 ^ rhs
        options = []
        for selected in range(1 << len(job.triples)):
            raw = list(feature_word(selected, job))
            if flipped:
                raw[len(job.triples)] ^= 1
            options.append((sum(raw[:job.weighted]), selected, tuple(raw)))
        weight, selected, y = min(options)
        assert weight == (3 if flipped else (2 if job is jobs[0] else 4))
        logical = example_ground(job, y, table)
        energy = (2 * sum((logical >> u) & (logical >> v) & 1 for u, v in rich.edges)
                  - logical.bit_count())
        assert energy == -5 * graph.number_of_edges() - len(graph) // 2 + weight
        named = lift_uniformly(case, frame, logical, Random(193873 + int(decorated)))
        repair = MeasuredNativeRepair(reader, pins, measured)
        assert repair.rank == 0 and repair.fiber.lift_count == 1 << (29 * len(rich))
        scores = []
        for ext in (named, repair.repair(named).word):
            assert case.logical(ext) == logical
            raw_phase_loss = sum(((ext & mask).bit_count() & 1) != rhs for mask, rhs in case.fiber.records)
            assert raw_phase_loss == len(rich) + rich.number_of_edges() + energy
            expected, word = case.native.complete(ext)
            assert all(word[v] == bit for v, bit in pins.items())
            assert all(sum(word[v] for v in scope) % 2 == bit for scope, bit in measured)
            measured_spins, decoded = read_word(word, case, job, groups)
            assert (measured_spins, decoded) == (logical, y)
            assert job.valid(decoded) == (not flipped)
            original, repeated = scoring.price(word)
            assert original == expected
            scores.append(repeated)
        assert 16 * scores[1] < 45 * scoring.pivots
        print('single literal reversed, selected triples, original cover, weight, matched-spin costs',
              flipped, selected, cover(selected, job.triples, job.size), weight, scores, flush=True)


if __name__ == '__main__':
    for layout in (False, True):
        physical(layout)
