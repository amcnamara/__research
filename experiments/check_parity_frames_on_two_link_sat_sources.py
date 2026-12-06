"""Independently score the two-link parity sections and test the attaining signed presentations."""

from collections import Counter, defaultdict
from itertools import product
from pathlib import Path
from random import Random
import sys

import networkx as nx

from binary_fork_projection_on_numbered_sat import projected_service_word
from check_binary_fork_projection_on_numbered_sat import two_link_rows
from check_binary_low_services_on_signed_sat_covers import literal_loss
from check_held_out_native_entry_of_the_two_plus_three_sat_service import ROW, file_digest, native_score
from independent_separating_parities_for_two_scope_sat import separating_parities, two_scope_word
from matched_components_at_the_clause_cutoff import maximum_matching
from parity_frames_on_two_link_sat_sources import (
    attachment_parities, attaining_frame, high_parity_deficit, transported_parity_word,
)
from reframing_safe_matching_on_two_signed_sat_regions import signed_rows
from separating_mixed_services_on_numbered_sat import numbered_service_pair
from transporting_old_sat_words_to_safe_matching_frames import FrameTransport


DIGESTS = {
    "969db644d2e991897d8ba7146123b4782516ffca719231f5b6b2f5ddb247b5d6": (820800, 442081),
    "6798d7fc22872cd0a51f4a7e12285b37e80a8faeb3b8979604f47dbf64f17a78": (1080000, 571681),
}


def all_high_section(counts):
    """Keep every high parity and nominate one compatible endpoint per matched low."""
    system = FrameTransport(counts)
    parity = {}
    for high, holes in system.holes.items():
        if high in system.source.highs:
            (parity[high],) = separating_parities(holes)
    choices = {}
    for low, ends in system.source.ends.items():
        choices[low] = {}
        for high, port in ends:
            mask, _ = parity[high]
            if mask == port:
                continue
            slot = mask if mask & port else port
            choices[low][high, slot] = port
    matched, _ = maximum_matching(system.source.lows, choices)
    wanted = defaultdict(dict)
    for low, (high, slot) in matched.items():
        port = choices[low][high, slot]
        j = port.bit_length()-1
        wanted[high][j] = system.preferred[high[j]]
    word = {}
    for high, (mask, rhs) in parity.items():
        corner = next(x for x in range(8) if (x & mask).bit_count() % 2 == rhs
                      and all((x >> j & 1) == b for j, b in wanted[high].items()))
        word.update((v, corner >> j & 1) for j, v in enumerate(high))
    return word, len(choices)-len(matched)


def local_checks():
    tests = 0
    # The four-cycle edges alternate the a,b shore and c,d shore.
    edges = ((0, 2), (2, 1), (1, 3), (3, 0))
    for choices in product(("left", "right", "xor"), repeat=4):
        for central in ("omitted", "c unit", "d unit", "xor with c", "xor with d"):
            for reverse in (False, True):
                served = defaultdict(list)
                for (left, right), kind in zip(edges, choices, strict=True):
                    bits = (int(not reverse), int(reverse)) if kind == "xor" else (1, 1)
                    assert (bits[0] if kind == "left" else bits[1] if kind == "right" else sum(bits)%2)
                    served[left].append(bits[0])
                    served[right].append(bits[1])
                assert all(any(pair) for pair in served.values())
                before = [int(central in ("c unit", "xor with c")),
                          int(central in ("d unit", "xor with d"))]
                for bit, v in zip(before, (2, 3), strict=True):
                    if bit:
                        corner = bit + 2*served[v][0] + 4*served[v][1]
                        holes = {3, 5, 7}
                        assert corner in holes and corner ^ 1 not in holes
                assert int(not any(before)) + sum(before) == 1
                tests += 1
    return tests


def family_checks():
    rng = Random(138609)
    for base in (nx.complete_graph(4), nx.cubical_graph(), nx.circular_ladder_graph(6),
                 nx.circular_ladder_graph(12)):
        r = len(base)//2
        initial = Counter(two_link_rows(base, numbering_seed=7))
        parts = high_parity_deficit(initial)
        word, deficit = all_high_section(initial)
        assert deficit == sum(parts) == literal_loss(initial, word) == len(two_scope_word(initial).omitted)
        corrected = attachment_parities(initial)
        assert high_parity_deficit(corrected) == (r, 0)
        names = sorted({abs(v) for row in corrected for v in row})
        shuffled = rng.sample(names, len(names))
        labels = {v: w if rng.randrange(2) else -w for v, w in zip(names, shuffled, strict=True)}
        hard = attaining_frame(signed_rows(corrected, labels))
        q = two_scope_word(hard)
        system = FrameTransport(hard)
        frame = system.from_word(q.word)
        assert len(q.omitted) == r and not any(q.word.values())
        assert all(sum(q.word[v] for v in support) % 2 == rhs for support, rhs in q.equations.values())
        assert frame.compatible_size == frame.maximum_size == 11*r
        assert frame.private_augmentations == frame.ownership_transfers == frame.high_changes == 0
        assert frame.default_word == frame.legalized
        assert len(hard) == 60*r and literal_loss(hard, q.word) == literal_loss(hard, frame.default_word) == r
        assert literal_loss(hard, projected_service_word(hard)) == 0
        print("Cells, initial omitted parity counts, attaining losses, matching rank",
              r, parts, (r, r), frame.maximum_size, flush=True)


def receive(path):
    digest = file_digest(path)
    printed = tuple(ROW.iter_unpack(path.read_bytes()))
    names = {abs(v) for row in printed for v in row}
    assert (len(printed), len(names)) == DIGESTS[digest]
    seen = []

    def choose(counts):
        direct = two_scope_word(counts)
        system = FrameTransport(counts)
        result = transported_parity_word(counts)
        seen.append((high_parity_deficit(counts), system.source.cost(direct.word), system.source.cost(result)))
        return result

    result = numbered_service_pair(printed, 4, choose)
    literal = tuple(native_score(printed, names, word) for word in result.words)
    assert ((4, 1), 4, 3) in seen
    assert (result.method, result.block_length) == ("signed triangles", 5)
    assert literal == result.costs == (15, 15)
    print("Original SHA-256, clauses, names, divisor, acquired costs, literal scores",
          digest, len(printed), len(names), result.block_length, seen, literal, flush=True)


if __name__ == "__main__":
    if sys.argv[1:]:
        for path in sys.argv[1:]:
            receive(Path(path))
    else:
        print("Local signed-parity and first-repair controls", local_checks(), flush=True)
        family_checks()
