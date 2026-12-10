"""Recover both permission signs from numbered rows and price the planar output after one off-host edit."""

from hashlib import sha256
from itertools import combinations

import numpy as np

from check_primal_deletions_on_planar_hall_reference_gates import gate_word, split_host
from check_shared_negations_on_matching_products import pack
from clique_permissions_on_a_three_occurrence_cover import PermissionHost
from naming_hall_cuts_with_one_unmatched_pair import zero_gated_native
from planar_reference_matchings_for_a_named_hall_word import planar_cut


def sorted_rows(rows):
    within = np.sort(rows, axis=1)
    order = np.lexsort((within[:, 2], within[:, 1], within[:, 0]))
    return within[order]


def parse(host, body, rows):
    private = np.max(np.abs(rows), axis=1) > len(host.fields)
    assert np.array_equal(sorted_rows(rows[~private]), body)
    program_rows = rows[private]
    addresses = {site: i for i, site in enumerate(host.permissions)}
    available = [None] * len(addresses)
    for row in program_rows:
        public = [int(a) for a in row if abs(a) <= len(host.fields)]
        if not public:
            continue
        assert len(public) == 1 and public[0] < 0
        site = -public[0]
        i = addresses[site]
        first = len(host.fields) + 1 + 3 * i
        assert available[i] is None
        available[i] = int(-first in row)
        assert set(row) == {-site, -first if available[i] else first, first + 1}
    assert None not in available
    manifest = np.asarray(tuple(host.printed_permissions(available)), dtype=np.int32)
    assert np.array_equal(sorted_rows(program_rows), sorted_rows(manifest))
    return available


def loss(rows, word):
    bits = np.frombuffer(word, dtype=np.uint8)
    return int(np.count_nonzero(np.all(bits[np.abs(rows)] == (rows < 0), axis=1)))


def received(vertices):
    n = 5
    host = PermissionHost(vertices, n + 1)
    cells = tuple(combinations(range(vertices), 2))
    body = np.asarray(host.clauses, dtype='<i4')
    sorted_body = sorted_rows(body)
    masks, files = [], []
    for x in (2363426, 2363442):
        enabled = tuple(int(v < 2 * n and (u // n == v // n or not (x >> (n * u + v - n)) & 1))
                        for u, v in cells)
        rows = np.concatenate((body, np.asarray(tuple(host.printed_permissions(enabled)), dtype='<i4')))
        np.random.default_rng(785343 + vertices).shuffle(rows, axis=0)
        rows[::1291] = rows[::1291, ::-1].copy()
        raw = parse(host, sorted_body, rows)
        seen = sum((1 ^ b) << (n * u + v - n) for (u, v), b in zip(cells, raw, strict=True)
                   if u < n <= v < 2 * n)
        assert seen == x
        masks.append(seen)
        files.append(rows)
    assert np.count_nonzero(files[0] != files[1]) == 1
    plane = planar_cut(n, split_host())
    assert gate_word(plane, masks, n) == [945, 0]
    wires = zero_gated_native(plane, host)
    args = pack([((1 << 25) - 1) ^ x for x in masks], n * n)
    bits = plane.circuit.evaluate(args, 3)
    words = [bytes((bits[w] >> i) & 1 for w in wires) for i in range(2)]
    assert not any(words[1]) and len(plane.circuit.inversions) == 3
    full = host.lift({v + 1 for v in range(10) if 945 >> v & 1}) + bytes(3 * len(cells))
    assert words[0] == full
    rect = host.lift(range(1, 11)) + bytes(3 * len(cells))
    prices = loss(files[0], words[0]), loss(files[1], words[0]), loss(files[0], rect)
    assert prices[:2] == (0, 1) and prices[2] > 0
    print('vertices, numbered clauses, actual positive word length, original/edited/rectangle losses',
          vertices, len(body) + 8 * len(cells), len(words[0]), prices, flush=True)
    print('original rows and positive word SHA256', sha256(files[0].tobytes()).hexdigest(),
          sha256(words[0]).hexdigest(), flush=True)
    assert len(files[0]) == len(body) + 8 * len(cells)


if __name__ == '__main__':
    for count in (11, 12):
        received(count)
