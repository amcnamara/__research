"""Audit public parity tables, hard-pin gauge probabilities and numerical feedback on whole CNFs."""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import ceil
from random import Random

import networkx as nx

from check_amplified_named_sat_words_from_reversible_preparations import checksum, literal_loss
from check_exact_native_passage_on_two_planar_vertex_bundles import exact_passage
from few_field_draws_from_numbered_ornamented_sat_stars import NumberedFewFieldSAT
from physical_sign_gauges_on_fixed_planar_sat_frames import (
    ScoreGaugeReader, canonical, even_gauge, free_groups, named_sites, pin_frame, physical,
    public_rows, read_gauge, replace_signs, transported,
)
from planar_independent_sets_in_named_buffered_sat_reference_words import independent_set_print
from pricing_observed_planar_sat_frames_at_the_native_verifier import (
    CUTOFF, FLOOR, ObservedFramePrices, pinned_price,
)


COUNTS = ((3643748841837875, 3639521523300459, 3710605088377594, 3706297094221089),
          (4268353145566670, 4271873302642430, 4273186937294552, 4276702549812203))


DIGESTS = (("d99ea225a82a8def54d84d0922c1eaab7c4386a178bb934914688ca8bf54a31e",
            "5512810b42808888264357bd5870afc36e18aa027591f4a5abe3d1237e3bb2ee",
            "a248bce1a7787817bbb728d8881bbaf0aa3a0b17b1c8efaf77d64620d7c4e43e"),
           ("be07ca4f77bca7da3659d6722a10eb603d3079b7e1dc94b0c7fd289450b535b8",
            "0d382bee57b346a9c9e756c122d0b87e18a63cb3f5013ac0b2e2ab8b44214c5e",
            "1897ccc8c29315a0c8b215a610a552e09f373434093f3bc428dbcab45fd1cfc0"))


def public_register(receiver):
    native = receiver.native
    changed = tuple(sorted(abs(native.mapping[native.checks.pivots[i]])
                           for i in receiver.fibers.changed))
    return (public_rows(receiver), named_sites(receiver, receiver.fibers.centers),
            changed, named_sites(receiver, receiver.fibers.pinned))


def check_one(decorated):
    graph = nx.MultiGraph()
    graph.add_edges_from([(0, 1)] * 3)
    raw = independent_set_print(graph, decorated, seed=193114 + decorated).native.printed
    assert checksum(raw) == DIGESTS[decorated][0]
    receiver = NumberedFewFieldSAT(raw)
    reader, pins = pin_frame(receiver)
    groups = free_groups(reader, receiver)
    frame = receiver.read_pins(pins)
    registered = public_register(receiver)
    assert len(registered[1]) == 2 and len(registered[2]) == 4 and len(pins) == 180
    assert len(groups) == 2 and all(len(g) == 30 for g in groups)
    assert len(Counter(s for _, s, _ in registered[0])) == 9
    p = sum(reader.multiplicities)
    assert (p, len(raw)) == (251, (570 + 180 * decorated) * 251)
    counts = exact_passage(reader, frame)
    assert tuple(int(rate * 2**58) for rate in counts) == COUNTS[decorated]
    assert ceil(Fraction(2, 3) / max(counts)) == (45 if decorated else 52)
    for signs in product(range(2), repeat=2):
        x = frame
        for group, sign in zip((g for g in reader.bundles if not g & reader.pinned), signs, strict=True):
            if (x & group).bit_count() % 2 != sign:
                x ^= group & -group
        assert sum(reader.prices(x).conditional) > (CUTOFF + Fraction(13, 8)) * p
    base_cost, base_word = receiver.native.complete(reader.section(frame))
    names = set(base_word)
    assert base_cost == literal_loss(raw, base_word, names)
    assert all(base_word[v] == bit for v, bit in pins.items())
    probe = ScoreGaugeReader(receiver, groups, pins)
    assert probe.width == 8 and probe.offset == 30 * p
    print('hard frame', decorated, checksum(raw), len(raw), len(names), base_cost,
          'counts/2^58', COUNTS[decorated], flush=True)
    for index, seed in enumerate((1301, 20261209), 1):
        flip = even_gauge(groups, Random(seed))
        moved = replace_signs(raw, flip)
        assert checksum(moved) == DIGESTS[decorated][index]
        assert all(tuple(map(abs, x)) == tuple(map(abs, y)) for x, y in zip(raw, moved, strict=True))
        new = NumberedFewFieldSAT(moved)
        fresh = ObservedFramePrices.received(new)
        assert public_register(new) == registered and free_groups(fresh, new) == groups
        assert physical(new, new.read_pins(pins), fresh.pinned) == pins
        assert all((sum(v in flip for v in g) % 2) == 0 for g in groups)
        sign_queries = []
        def query_sign(i, j):
            sign_queries.append((i, j))
            return moved[i][j] > 0
        assert read_gauge(raw, query_sign, groups) == flip and len(set(sign_queries)) == 58
        replies = []
        def numeric(word):
            assert all(word[v] == b for v, b in pins.items())
            value = literal_loss(moved, word, names)
            replies.append(value)
            return value
        recovered = probe.read(numeric)
        assert recovered == flip and len(replies) == 8 and all(x > CUTOFF * p for x in replies)
        returned = transported(base_word, recovered)
        stale = literal_loss(moved, base_word, names)
        repaired = literal_loss(moved, returned, names)
        stale_opt, stale_word = new.native.complete(canonical(new, base_word))
        live, live_word = new.native.complete(fresh.section(new.read_pins(pins)))
        assert literal_loss(moved, stale_word, names) == stale_opt
        assert literal_loss(moved, live_word, names) == live == repaired == base_cost
        assert all(live_word[v] == b == returned[v] for v, b in pins.items())
        assert repaired < CUTOFF * p < stale_opt <= stale
        print('gauge', decorated, seed, len(flip), checksum(moved), 'stale/optimized/transport/signed',
              stale, stale_opt, repaired, live, 'numeric replies', replies, flush=True)


def main():
    assert min(pinned_price(a, b, s) for a, b in ((14, 15), (15, 14), (15, 15))
               for s in (-1, 1)) > Fraction(59, 10)
    assert FLOOR > CUTOFF
    assert (Fraction(3, 2) * CUTOFF + 2 * Fraction(59, 10)) * 35 > (CUTOFF + Fraction(13, 8)) * Fraction(251, 2)
    for decorated in (False, True):
        check_one(decorated)


if __name__ == '__main__':
    main()
