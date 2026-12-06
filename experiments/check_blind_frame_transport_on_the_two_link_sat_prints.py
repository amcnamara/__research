"""Replay signed matching frames from serialized native clauses and independently score every bit."""

from collections import Counter, defaultdict
from hashlib import sha256
from itertools import product
from pathlib import Path
from struct import iter_unpack
from tempfile import TemporaryDirectory
from time import perf_counter
from unittest.mock import patch
import subprocess
import sys

import numpy as np
import networkx as nx

import reading_binary_low_services_from_supported_triangles as triangles
from binary_fork_projection_on_numbered_sat import projected_numbered_pair, projected_service_word
from identical_fork_requests_in_signed_sat_scopes import fitted_requests, numbered_request_pair
from independent_separating_parities_for_two_scope_sat import read_scopes, two_scope_word
from replaying_cut_orientations_on_the_numbered_folded_quotient import lift_literal_word
from separating_mixed_services_on_numbered_sat import numbered_service_pair, separated_numbered_pair
from setting_matched_sites_last_on_numbered_folded_sat import matching_last_old_word
from transporting_old_sat_words_to_safe_matching_frames import FrameTransport


def signed_cost(counts, word):
    return sum(weight for row, weight in counts.items()
               if all(word[abs(lit)] == (lit < 0) for lit in row))


def seed_comparison(rows):
    system = FrameTransport(rows)
    projection = projected_service_word(rows)
    seeds = (
        ("safe", system.source.fit().word),
        ("matched-last", matching_last_old_word(rows)),
        ("constant zero", dict.fromkeys(system.sites, 0)),
        ("constant one", dict.fromkeys(system.sites, 1)),
        ("parity", two_scope_word(rows).word),
        ("distinct requests", fitted_requests(rows).word),
        ("binary projection", projection),
    )
    records = []
    for name, word in seeds:
        frame = system.from_word(word)
        before = signed_cost(rows, word)
        after = signed_cost(rows, frame.default_word)
        assert after <= before
        records.append((name, before, after, frame.compatible_size, frame.maximum_size,
                        frame.repairs, frame.high_changes))
    return records


class LiteralFile:
    """Score signed integer triples directly, without decoding a pivot, path or clause gadget."""

    def __init__(self, data):
        self.rows = np.frombuffer(data, dtype="<i4").reshape(-1, 3)
        self.names = np.unique(np.abs(self.rows))
        assert self.names.size and self.names[0] > 0
        self.count = len(self.names)

    def score(self, word):
        assert len(word) == self.count
        bits = np.full(int(self.names[-1])+1, -1, dtype=np.int8)
        for v, bit in word.items():
            if not 0 < v < len(bits) or bit not in (0, 1):
                raise ValueError("word has an invalid site or bit")
            bits[v] = bit
        assert np.all(bits[self.names] >= 0)
        failed = []
        unique = None
        for start in range(0, len(self.rows), 32768):
            block = self.rows[start:start+32768]
            truth = bits[np.abs(block)] == (block > 0)
            counts = truth.sum(axis=1)
            failed.extend(start + np.flatnonzero(counts == 0))
            if unique is None:
                singles = np.flatnonzero(counts == 1)
                if len(singles):
                    index = int(singles[0])
                    unique = start+index, int(abs(block[index][truth[index]][0]))
        assert unique is not None
        index, v = unique
        # This independently exhibited row becomes false after changing just one named bit.
        row = self.rows[index]
        bits[v] ^= 1
        assert not np.any(bits[np.abs(row)] == (row > 0))
        indices = np.asarray(failed, dtype="<i8")
        return len(indices), sha256(indices.tobytes()).hexdigest()[:16], (index+1, v)


def certify_fixed_selectors(printed, literal, raw, coords, clauses):
    """Tabulate each connected physical endpoint component at every one of its selector corners."""
    stars = {}
    signed = defaultdict(list)
    for offset in range(0, len(raw.rows), 30):
        banks = [[], []]
        actual = raw.rows[offset:offset+30]
        for pivot, x, y in actual:
            a, ax = coords[abs(x)]
            b, by = coords[abs(y)]
            endpoints = sorted(((a, ax ^ int(x < 0)), (b, by ^ int(y < 0))))
            (a, sx), (b, sy) = endpoints
            banks[int(pivot < 0)].append((a, b, sx, sy))
        signature = tuple(tuple(sorted((a, b, sx ^ sy) for a, b, sx, sy in bank)) for bank in banks)
        swap = int(signature[1] < signature[0])
        canonical = tuple(sorted(signature))
        assert signature[0] != signature[1]
        stars[abs(actual[0][0])] = canonical, swap
        for bank, entries in enumerate(banks):
            signed[canonical].extend((bank ^ swap, *edge) for edge in entries)
    graph = nx.Graph()
    measured = {}
    selectors = {signature: i for i, signature in enumerate(sorted(signed), 1)}
    for signature, selector in selectors.items():
        masks = defaultdict(Counter)
        for bank, a, b, sx, sy in signed[signature]:
            masks[bank, a, b][sx, sy] += 1
        assert len(masks) == 30
        for (bank, a, b), observed in masks.items():
            (sx, sy), (tx, ty) = sorted(observed)
            assert (sx ^ tx, sy ^ ty) == (1, 1) and set(observed.values()) == {5}
            assert not graph.has_edge(a, b)
            graph.add_edge(a, b)
            measured[a, b] = selector, bank, observed

    totals, holes, _ = read_scopes(clauses)
    assert Counter(totals.values()) == {2: 48, 3: 48}
    assert all(len(holes[scope]) == n for scope, n in totals.items())
    example = {v: min(holes[scope]) >> j & 1 for scope, n in totals.items() if n == 2
               for j, v in enumerate(scope)}
    assert len(example) == len(selectors)
    exterior = {}
    induced = Counter()
    comparisons = price = 0
    for component in nx.connected_components(graph):
        sites = tuple(sorted(component))
        assert len(sites) in (2, 3)
        edges = [(a, b, *measured[a, b]) for i, a in enumerate(sites) for b in sites[i+1:]
                 if graph.has_edge(a, b)]
        names = [p for _, _, p, _, _ in edges]
        assert len(names) == len(set(names)) == (1 if len(sites) == 2 else 3)
        clause = tuple(sorted(((-p if bank else p) for _, _, p, bank, _ in edges), key=abs))
        if len(clause) == 3:
            induced[clause] += 1
        for bits in product((0, 1), repeat=len(names)):
            z = dict(zip(names, bits, strict=True))
            corners = []
            for values in product((0, 1), repeat=len(sites)):
                y = dict(zip(sites, values, strict=True))
                local = sum(obs[y[a], y[b]] for a, b, p, bank, obs in edges if z[p] == bank)
                corners.append((local, values))
                comparisons += 1
            optimum, fill = min(corners)
            assert optimum == (5 if len(clause) == 3 and signed_cost({clause: 1}, z) else 0)
            if all(example[p] == bit for p, bit in z.items()):
                exterior.update(zip(sites, fill, strict=True))
                price += optimum

    assert induced == clauses and price == 5*signed_cost(clauses, example)
    fixed = {v: example[selectors[signature]] ^ swap for v, (signature, swap) in stars.items()}
    mode = len(printed) == 25*len(raw.rows)
    assert len(printed) == (25 if mode else 19)*len(raw.rows)
    identity = {int(v): int(v) for v in literal.names}
    names = {abs(x) for _, a, b in raw.rows for x in (a, b)}
    for flip in (0, 1):
        endpoints = {v: exterior[coords[v][0]] ^ coords[v][1] ^ flip for v in names}
        word, cost = lift_literal_word(printed, raw.rows, mode, identity, fixed | endpoints, price)
        assert literal.score(word)[0] == cost == price
    print("Fixed selectors: signatures, quotient endpoint pairs, old clauses, old scopes,",
          "local table entries, example old and fixed native losses",
          len(selectors), len(measured), sum(induced.values()), len(totals), comparisons, price//5,
          (price, price), flush=True)
    assert (len(selectors), len(measured), sum(induced.values()), len(totals), comparisons, price) == (
        144, 4320, 240, 96, 44160, 365)


def trace_pair(rows, literal, name, reader, audit=None):
    lengths, accepted, callbacks, context = [], [], [], []
    original = triangles.full_block_quotients
    decode = triangles.read_triangle_clauses

    def trace_quotients(source, candidates):
        def visit():
            for length in candidates:
                lengths.append(length)
                yield length
        for length, quotient in original(source, visit()):
            accepted.append(length)
            context[:] = [source, quotient.coordinates]
            yield length, quotient

    def trace_clauses(factors):
        counts, components = decode(factors)
        callbacks.append((accepted[-1], counts))
        if audit is not None:
            audit(rows, literal, *context, counts)
        return counts, components

    started = perf_counter()
    with patch.object(triangles, "full_block_quotients", trace_quotients), \
         patch.object(triangles, "read_triangle_clauses", trace_clauses):
        result = reader(rows)
    scores = tuple(literal.score(word) for word in result.words)
    assert tuple(score[0] for score in scores) == result.costs
    print(name, result.method, result.block_length, result.costs, scores,
          "divisors tried", lengths, "quotients", accepted,
          "triangle decodes", [length for length, _ in callbacks],
          "seconds", round(perf_counter()-started, 2), flush=True)
    return result.costs, callbacks


def receive(path):
    data = path.read_bytes()
    literal = LiteralFile(data)
    rows = tuple(iter_unpack("<iii", data))
    costs = {}
    received = []

    def parity(rows):
        return two_scope_word(rows).word

    def transported(rows):
        return FrameTransport(rows).from_word(parity(rows)).default_word

    def request_frame(rows):
        return FrameTransport(rows).from_word(fitted_requests(rows).word).default_word

    for name, reader in (
        ("parity", lambda r: numbered_service_pair(r, 4, parity)),
        ("parity frame", lambda r: numbered_service_pair(r, 4, transported)),
        ("published distinct requests", lambda r: numbered_request_pair(r, 4)),
        ("request frame", lambda r: numbered_service_pair(r, 4, request_frame)),
        ("published separator", lambda r: separated_numbered_pair(r, 4)),
        ("published projection", lambda r: projected_numbered_pair(r, 4)),
    ):
        audit = certify_fixed_selectors if name == "published projection" else None
        costs[name], observations = trace_pair(rows, literal, name, reader, audit)
        received.extend(counts for _, counts in observations)
    assert received and all(counts == received[0] for counts in received)
    comparisons = seed_comparison(received[0])
    print("Old seeds (before, after, compatible slots, full slots, repaired highs, retuned highs)",
          comparisons, flush=True)
    # The file identity and expected outcomes are inspected only after the readers have returned.
    digest = sha256(data).hexdigest()
    sizes = {
        "969db644d2e991897d8ba7146123b4782516ffca719231f5b6b2f5ddb247b5d6": (820800, 442081),
        "6798d7fc22872cd0a51f4a7e12285b37e80a8faeb3b8979604f47dbf64f17a78": (1080000, 571681),
    }
    assert (len(rows), literal.count) == sizes[digest]
    assert costs == {"parity": (20, 20), "parity frame": (15, 15),
                     "published distinct requests": (0, 0), "request frame": (0, 0),
                     "published separator": (20, 20), "published projection": (0, 0)}
    assert [(entry[1], entry[2]) for entry in comparisons] == [
        (4, 4), (7, 4), (39, 3), (31, 3), (4, 3), (0, 0), (0, 0)]
    print("Verified", digest, len(rows), literal.count, costs, flush=True)


if __name__ == "__main__":
    if len(sys.argv) == 2:
        receive(Path(sys.argv[1]))
    elif len(sys.argv) == 1:
        with TemporaryDirectory(prefix="pnp-blind-frame-") as scratch:
            folder = Path(scratch)
            emitter = Path(__file__).with_name("check_binary_fork_projection_on_numbered_sat.py")
            subprocess.run([sys.executable, "-Bu", str(emitter), "--emit", scratch], check=True)
            for filename in ("bare.rows", "decorated.rows"):
                subprocess.run([sys.executable, "-Bu", __file__, str(folder/filename)], check=True)
    else:
        raise SystemExit("receive one signed row file, or run both pinned controls with no arguments")
