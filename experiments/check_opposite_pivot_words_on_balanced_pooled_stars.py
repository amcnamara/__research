"""Cross-score the pooled physical reader and a complementary pivot template on balanced stars."""

import base64
import hashlib
import json
import struct
import sys
import zlib
from collections import Counter
from itertools import combinations, product
from pathlib import Path
from random import Random

from check_rational_partition_on_a_new_numbered_sat_packet import shuffled_print
from check_unconditioned_three_occurrence_native_sources import literal_score
from direct_native_costs_on_pooled_numbered_sat_stars import numbered_native_pair, pool_stars, pivot_minimum
from high_girth_tables_for_balanced_pivot_sources import ordinary_rows
from numbering_and_sibling_pairs_on_both_native_sat_printers import record_from_native
from opposite_pivot_words_from_two_shared_exterior_sites import (
    binary_word, opposite_roster_pair, published_rosters, shared_pivot_floors,
)


def balanced_walsh_rows(edges, seed, *, inconsistent=False):
    """Each pair of terminals is placed in a separate 64-star roster with 58 private names."""
    rng = Random(seed)
    vertices = sorted({v for edge in edges for v in edge})
    colors = {v: rng.getrandbits(1) for v in vertices}
    next_site = max(vertices) + 1
    frames = []
    for i, (u, v) in enumerate(edges):
        heads = [u, v, *range(next_site, next_site+28)]
        tails = list(range(next_site+28, next_site+58))
        next_site += 58
        hidden = [colors[u] ^ (i % 2), colors[v] ^ (i % 2) ^ int(inconsistent and i == 0),
                  *(rng.getrandbits(1) for _ in range(28))]
        for s in range(32):
            frame = []
            for j, (h, t) in enumerate(zip(heads, tails)):
                head_neg = hidden[j] ^ (j < 15)
                tail_neg = head_neg ^ ((s & (1+j)).bit_count() % 2)
                frame.extend((-h if head_neg else h, -t if tail_neg else t))
            frames.append(tuple(frame))
            frames.append(tuple(-x for x in (*frame[30:], *frame[:30])))
    names = list(range(1, next_site))
    rng.shuffle(names)
    switched = {v: n * (-1 if rng.getrandbits(1) else 1) for v, n in enumerate(names, 1)}
    return ordinary_rows([(i, tuple(switched[abs(x)] * (-1 if x < 0 else 1) for x in frame))
                          for i, frame in enumerate(frames)])


def nae_roster_rows(clauses):
    """Every triple gets (a OR b) AND NOT c in its first orientation and a disjoint filler."""
    next_site = 1 + max(abs(v) for s in clauses for v in s)
    frames = []
    for a, b, c in clauses:
        d = next_site
        extra = list(range(next_site+1, next_site+57))
        next_site += 57
        for sign in (1, -1):
            # Normalize the second bank so its pairs give the same desired binary clauses.
            normalized = (a, b, -c, sign*d, *extra)
            frame = normalized[:30] + tuple(-v for v in normalized[30:])
            frames.extend((frame, tuple(-v for v in (*frame[30:], *frame[:30]))))
    return ordinary_rows(list(enumerate(frames)))


def actual_shared_cost(source, word):
    result = 0
    for i in range(len(source.stars)):
        equal = [0, 0]
        for p, a, b in source.rows[30*i:30*i+30]:
            if word[abs(a)] ^ (a < 0) == word[abs(b)] ^ (b < 0):
                equal[p < 0] += 1
        result += min(equal)
    return result


def pooled_table(source):
    names = {abs(v) for row in source.rows for v in row[1:]}
    stars = ((source.rows[30*i:30*i+30], 1) for i in range(len(source.stars)))
    return pool_stars(stars, {v: (v, 0) for v in names})


def raw_checks(printed, words, claimed):
    names = {abs(v) for row in printed for v in row}
    for word, cost in zip(words, claimed, strict=True):
        assert word.keys() == names and all(b in (0, 1) for b in word.values())
        assert literal_score(printed, word) == cost


def retain_words(printed, candidates, entry, *, write):
    """Archive every named bit in ascending ID, with the ordered signed input bound to its hash."""
    digest = hashlib.sha256()
    for triple in printed:
        digest.update(struct.pack("<iii", *triple))
    sites = {abs(v) for row in printed for v in row}
    n = len(sites)
    assert sites == set(range(1, n+1))
    header = {"clauses": len(printed), "sites": n, "clauses_sha256": digest.hexdigest()}
    if write:
        entry.update(header)
    else:
        assert all(entry[key] == value for key,value in header.items())
    for name, (words, costs) in candidates.items():
        if write:
            entry[name] = {"costs": list(costs), "words": []}
        else:
            assert tuple(entry[name]["costs"]) == costs
        for j, word in enumerate(words):
            if write:
                packed = bytearray((n+7)//8)
                for v, bit in word.items():
                    packed[(v-1)//8] |= bit << ((v-1)%8)
                encoded = base64.b64encode(zlib.compress(bytes(packed), 9)).decode("ascii")
                entry[name]["words"].append(encoded)
            packed = zlib.decompress(base64.b64decode(entry[name]["words"][j], validate=True))
            assert len(packed) == (n+7)//8
            restored = {v: (packed[(v-1)//8] >> ((v-1)%8)) & 1 for v in sites}
            assert restored == word and literal_score(printed, restored) == costs[j]


def walsh_replay(edges, seed, inconsistent, *, primary, archive=None, write=False):
    raw = balanced_walsh_rows(edges, seed, inconsistent=inconsistent)
    receipts = []
    for dec in (False, True):
        printed = shuffled_print(raw, dec)
        src, _ = record_from_native(printed)
        groups = published_rosters(src)
        sites = {v for g in groups for v in g.sites}
        assert Counter(v for row in src.rows for v in row[1:] if v > 0) == Counter(
            -v for row in src.rows for v in row[1:] if v < 0)
        if len(edges) > 1:
            assert binary_word(sites, [s for g in groups for s in sorted(g.pairs)]) is None
        assert binary_word(sites, [(a,b) for _,a,b in src.rows]) is None
        entry = opposite_roster_pair(printed)
        raw_checks(printed, entry.words, entry.costs)
        assert entry.boundary_sizes == (2,)*len(edges) and sum(entry.costs) <= entry.edit_bound
        assert entry.perfect_status == ("inconsistent two-site constraints" if inconsistent else "perfect")
        if not inconsistent:
            assert entry.costs == (0, 0)
            assert all(entry.words[0][abs(v)] ^ entry.words[1][abs(v)]
                       for row in src.rows for v in row)
        floor = shared_pivot_floors(src)
        assert all((g.pivots,g.total_bias,g.total_cross,g.floor) == (64,0,0,394) for g in floor)
        assert len(floor) == len(edges)
        pooled = pooled_table(src)
        cost_checks = []
        for word in entry.words:
            J = actual_shared_cost(src, word)
            assert J == pivot_minimum(pooled, word) >= sum(x.floor for x in floor)
            cost_checks.append(J)
        assert 8*sum(x.floor for x in floor) > 45*len(src.stars)
        direct = None
        if primary:
            rival = numbered_native_pair(printed)
            raw_checks(printed, rival.words, rival.costs)
            common = actual_shared_cost(src, rival.words[0])
            assert common == actual_shared_cost(src, rival.words[1]) >= sum(x.floor for x in floor)
            direct = (rival.method, rival.block_length, rival.shared_cost, rival.costs, common)
            if archive is not None:
                key = f"{seed}-{'reversed' if inconsistent else 'consistent'}-{'decorated' if dec else 'bare'}"
                if write:
                    archive[key] = {}
                retain_words(printed, {"opposite": (entry.words, entry.costs), "pooled": (rival.words, rival.costs)},
                             archive[key], write=write)
        receipts.append((len(printed), len(src.stars), entry.boundary_sizes, entry.local_calls,
                         entry.majority_costs, entry.edit_bound, entry.costs, cost_checks[0], direct))
    return receipts


def same_price_and_exact_loss(edges, seed):
    """The complete pooled table is identical after one genuine signed pair change."""
    rng = Random(407)
    checked = 0
    for dec in (False, True):
        inputs = [shuffled_print(balanced_walsh_rows(edges, seed, inconsistent=flag), dec)
                  for flag in (False, True)]
        records = [record_from_native(printed)[0] for printed in inputs]
        assert inputs[0] != inputs[1] and pooled_table(records[0]) == pooled_table(records[1])
        for src in records:
            normalized = []
            for group in published_rosters(src):
                # Each head is uniquely forced in its local zero-orientation binary formula.
                base = binary_word(group.sites, sorted(group.pairs))
                forced = {v: b for v, b in base.items() if
                          binary_word(group.sites, sorted(group.pairs), [v if not b else -v]) is None}
                assert len(forced) == 30
                normalized.append((group, forced))
            for _ in range(20):
                x = {v: rng.getrandbits(1) for g, _ in normalized for v in g.sites}
                defects = 0
                for g, heads in normalized:
                    pivot = rng.getrandbits(1)
                    x.update((p, pivot) for p in g.pivots)
                    defects += sum((x[v] ^ pivot) != b for v, b in heads.items())
                assert all(literal_score(src.rows, {v: b ^ t for v, b in x.items()}) == 16*defects
                           for t in (0, 1))
                checked += 1
    return checked


def three_site_control():
    ring = [(1, 2, 3), (-1, 2, 3), (1, -2, 3), (1, 2, -3)]
    output = []
    for clauses in (ring[:-1], ring):
        raw = nae_roster_rows(clauses)
        for dec in (False, True):
            printed = shuffled_print(raw, dec)
            src, _ = record_from_native(printed)
            groups = published_rosters(src)
            assert len(groups) == len(clauses)
            allowed = set()
            for values in product((0, 1), repeat=3):
                by_site = dict(zip((1, 2, 3), values))
                feasible = True
                for group in groups:
                    signs = [v if by_site[v] else -v for v in (1, 2, 3)]
                    feasible &= any(binary_word(group.sites, sorted(group.pairs), [t*s for s in signs])
                                    is not None for t in (1, -1))
                literal = all(len({by_site[abs(v)] ^ (v < 0) for v in row}) > 1 for row in clauses)
                assert feasible == literal
                if literal:
                    allowed.add(values)
            assert len(allowed) == (2 if len(clauses) == 3 else 0)
            entry = opposite_roster_pair(printed)
            raw_checks(printed, entry.words, entry.costs)
            assert entry.boundary_sizes == (3,)*len(clauses)
            assert sum(entry.costs) <= entry.edit_bound < 45*len(src.stars)/16
            output.append((len(printed), len(allowed), entry.edit_bound, entry.costs))
    return output


if __name__ == "__main__":
    triangle = [(1, 2), (2, 3), (3, 1)]
    archive_path = Path(__file__).with_name("opposite_pivot_native_words.json")
    write = sys.argv[1:] == ["--write-words"]
    assert write or not sys.argv[1:]
    archive = {} if write else json.loads(archive_path.read_text())
    for seed in (6120, 6127):
        for inconsistent in (False, True):
            results = walsh_replay(triangle, seed, inconsistent, primary=True, archive=archive, write=write)
            expected_direct = {6120: (515, 502), 6127: (567, 569)}[seed][inconsistent]
            assert all(r[-1][3] == (expected_direct,)*2 and r[6] == ((16,16) if inconsistent else (0,0))
                       for r in results)
            print("Two received triangle layouts", seed, inconsistent, results, flush=True)
    if write:
        archive_path.write_text(json.dumps(archive, indent=2, sort_keys=True)+"\n")
    print("Identical pooled tables and independently assigned exact two-word costs",
          same_price_and_exact_loss(triangle, 6127), flush=True)
    grid = [(3*i+j+1, 3*a+b+1) for i,j in product(range(3), repeat=2)
            for a,b in ((i+1,j),(i,j+1)) if a < 3 and b < 3]
    print("Two complete connected grid layouts", walsh_replay(grid, 6127, False, primary=False), flush=True)
    print("Three-port NAE feasibility and the majority words", three_site_control(), flush=True)
