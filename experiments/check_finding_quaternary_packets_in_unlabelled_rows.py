"""Recover shuffled addition prints, price competing covers and check original named witnesses."""

from collections import Counter
from itertools import product
from math import comb
from random import Random
from unittest.mock import patch

import check_recovering_quaternary_addition_from_signed_packets as old
from balanced_native_witnesses_from_seven_windows import balanced_source, extend_word
from check_sat_loss_at_five_row_junctions import literal_masks, loss
from finding_quaternary_packets_in_unlabelled_rows import (
    SignedScopes, UnlabelledAdditions, choose_bridges, recover_groups,
)
from recovering_quaternary_addition_from_signed_packets import PERMUTATIONS, SignedAdditionNetwork, signed_packet


def flat_input(register_count, specs, rng):
    regs, packets, last = old.encoded(register_count, specs, rng)
    # Public as well as private coordinates may be complemented after the print.
    switches = {i for i in range(1, last+1) if rng.randrange(2)}
    signed = [(p, tuple(tuple(-v if abs(v) in switches else v for v in row) for row in rows))
              for p, rows in packets]
    flat = [row for _, rows in signed for row in rows]
    rng.shuffle(flat)
    return flat, regs, signed, last


def presentations():
    regs = ((1, 2), (3, 4), (5, 6))
    sizes, tested, native = Counter(), set(), 0
    for frames in product(PERMUTATIONS, repeat=3):
        (_, rows), last = signed_packet(regs, (0, 1, 2), frames, 6)
        source = SignedScopes(rows)
        fixed, switches = source.bridge_components()
        assert len(source.anchors) == 1 and last in source.anchors and not switches
        r, p, _ = recover_groups(source, fixed, 0)
        assert len(r) == 3 and len(p) == 1
        sizes[len(rows)] += 1
        # All six linear parts per frame; translations have already gone through the signed parser.
        key = tuple(tuple(x ^ f[0] for x in f) for f in frames)
        if key not in tested:
            tested.add(key)
            network = SignedAdditionNetwork(r, p)
            masks = literal_masks(rows)
            expected = {x for x in range(1 << last) if not loss(masks, x)}
            assert {network.unrank(i) for i in range(network.count)} == expected
            assert len(expected) == 16
            native += (1 << last)*len(rows)
    assert sizes == {16: 512, 20: 3072, 24: 6144, 28: 4096} and len(tested) == 216
    return sorted(sizes.items()), len(tested), native


def equivalent_local_covers(rng):
    checks = distinct_helpers = 0
    for frames in ((old.IDENTITY,)*3, ((0, 3, 2, 1), old.IDENTITY, old.IDENTITY)):
        rows, _, _, last = flat_input(3, [((0, 1, 2), frames)], rng)
        first = UnlabelledAdditions(rows)
        words = {first.unrank(i) for i in range(first.count)}
        raw = {v for pair in first.registers for v in pair}
        for i in range(first.pairing_count):
            other = UnlabelledAdditions(rows, names=last, pairing_index=i)
            assert {other.unrank(j) for j in range(other.count)} == words
            assert other.projection_size == 1
            distinct_helpers += {v for pair in other.registers for v in pair} != raw
            checks += other.count
        assert first.pairing_count >= 2
    assert distinct_helpers
    return checks, distinct_helpers


def linear_sources(rng):
    controls = []
    for k in (3, 4, 12, 51):
        ids = old.IDENTITY
        specs = [((i, k+i, (i+1) % k), (ids, ids, ids)) for i in range(k)]
        rows, _, _, _ = flat_input(2*k, specs, rng)
        net = UnlabelledAdditions(rows)
        assert net.cycle_options == ((k, 1),) and net.count == 4**k
        assert not loss(literal_masks(rows), net.draw(rng))
        controls.append((k, net.count.bit_length()-1))
    pasch = ((0, 1, 2), (0, 3, 4), (5, 1, 3), (5, 4, 2))
    total = 0
    for _ in range(12):
        specs = [(p, rng.choices(PERMUTATIONS, k=3)) for p in pasch]
        rows, regs, packets, last = flat_input(6, specs, rng)
        net = UnlabelledAdditions(rows)
        labeled = SignedAdditionNetwork(regs, packets, names=last)
        assert net.count == labeled.count and net.projection_size == labeled.projection_size
        assert {net.unrank(i) for i in range(net.count)} == {labeled.unrank(i) for i in range(labeled.count)}
        total += net.count
    return controls, total


def reciprocal_specs(k, crossed=False, unequal_offset=False):
    specs = []
    a, b = 2*k, 2*k+1
    ids = old.IDENTITY
    for i in range(k):
        x, z = 2*i, 2*i+1
        specs.append(((x, a, z), (ids,)*3))
        shift = old.transform(ids, offset=1) if unequal_offset and i == 0 else ids
        specs.append(((z, b, x), (ids, ids, shift)))
    if crossed:
        specs.append(((a, b, 2*k+2), (old.CROSS, old.CROSS, ids)))
    return 2*k+2+int(crossed), specs


def brute_bridges(source):
    fixed, options = source.bridge_components()
    accepted = []
    for mask in range(1 << len(options)):
        matching = dict(fixed)
        for i, pair in enumerate(options):
            matching.update(pair[(mask >> i) & 1])
        try:
            recover_groups(source, matching, 0)
        except ValueError:
            continue
        accepted.append(mask)
    chosen, _ = choose_bridges(source, fixed, options)
    assert chosen in accepted
    return accepted, 1 << len(options)


def reciprocal_controls(rng):
    records, attempts, words, alternate_ranks = [], 0, 0, 0
    for k in (2, 3, 5, 8, 64):
        for crossed in (False, True):
            n, specs = reciprocal_specs(k, crossed)
            rows, _, _, _ = flat_input(n, specs, rng)
            net = UnlabelledAdditions(rows)
            assert net.count == 4**(k+1) and net.projection_size == (8 if crossed else 1)
            assert net.cycle_options == ((2, 2),)*k and net.selection_clauses >= k
            assert net.count * 4**(k+1+int(crossed)) == 4**len(net.registers)
            if k <= 8:
                masks, visited = brute_bridges(SignedScopes(rows))
                assert len(masks) == 2 and masks[0] ^ masks[1] == (1 << k)-1
                attempts += visited
                if k <= 3:
                    others = [UnlabelledAdditions(rows, bridge_index=mask) for mask in masks]
                    assert set(others[0].registers) != set(others[1].registers)
                    sets = [{v.unrank(i) for i in range(v.count)} for v in others]
                    assert sets[0] == sets[1] and all(v.projection_size == net.projection_size for v in others)
                    words += sum(map(len, sets))
            literal = literal_masks(rows)
            assert all(not loss(literal, net.draw(rng)) for _ in range(4))
            records.append((k, crossed, net.projection_size, net.selection_clauses))
    for k in (2, 3, 4):
        # Arbitrary off-cycle port frames can insert singleton and shared XOR aliases.
        for _ in range(16):
            specs = []
            for i in range(k):
                x, z = 2*i, 2*i+1
                a, b = rng.sample(range(2*k, 2*k+3), 2)
                specs += [((x, a, z), (old.IDENTITY, rng.choice(PERMUTATIONS), old.IDENTITY)),
                          ((z, b, x), (old.IDENTITY, rng.choice(PERMUTATIONS), old.IDENTITY))]
            rows, regs, packets, last = flat_input(2*k+3, specs, rng)
            net = UnlabelledAdditions(rows, names=last)
            labeled = SignedAdditionNetwork(regs, packets, names=last)
            assert (net.count, net.projection_size) == (labeled.count, labeled.projection_size)
            accepted, visited = brute_bridges(SignedScopes(rows))
            for mask in accepted:
                alternative = UnlabelledAdditions(rows, names=last, bridge_index=mask)
                assert (alternative.count, alternative.projection_size) == (net.count, net.projection_size)
                alternate_ranks += 1
            attempts += visited
    return records, attempts, words, alternate_ranks


def original_expanders():
    # Replay the predecessor's RNG stream to test the identical published signed input.
    rng = Random(310720)
    old.local_tables(rng)
    old.modular_systems(rng)
    old.cycle_cases(rng)
    old.crossing_cells(rng)
    shuffle = Random(9432)

    def decode(_registers, packets, *, names):
        rows = [row for _, packet in packets for row in packet]
        shuffle.shuffle(rows)
        return UnlabelledAdditions(rows, names=names)

    with patch.object(old, "SignedAdditionNetwork", side_effect=decode):
        cases = old.expanding_controls(rng)
    assert cases[-1] == (8, 832, 5178, 20200, 64, 4, 834)
    return cases


def physical_order(rng):
    rows, _, _, n = flat_input(5, [((0, 1, 2), (old.IDENTITY,)*3),
                                  ((0, 3, 4), (old.CROSS, old.IDENTITY, old.IDENTITY))], rng)
    network = UnlabelledAdditions(rows, names=n)
    assert network.count == 64
    # The physical entry uses the user's interleaving, even though witness search groups the rows.
    with patch("completing_balanced_physical_witnesses.balanced_full_sampler",
               side_effect=lambda n, rs, order, draw, **kw: (n, rs, order, draw)):
        width, received, order, draw = network.physical_sampler(2)
        assert (width, received, order) == (n, tuple(rows), 2)
        assert tuple(row for packet in network.packets for row in packet.rows) != received
        assert all(not loss(literal_masks(rows), draw(rng)) for _ in range(32))
    # Actual balanced recurrence of a recovered packet, including every named helper and pad.
    small, _, _, n = flat_input(3, [((0, 1, 2), (old.IDENTITY,)*3)], rng)
    local = UnlabelledAdditions(small, names=n)
    registers, expanded = balanced_source(n, small)
    masks = literal_masks(expanded)
    for i in range(local.count):
        witness = local.unrank(i)
        for pad in (0, 1):
            assert not loss(masks, extend_word(n+2, witness, pad))
    # Drive the existing joint physical miniature with the newly recognized witness generator.
    from functools import lru_cache
    from check_xor_output_parity_path import small as miniature
    from completing_balanced_physical_witnesses import GrowingParityStage, UniformMaximumCorrection
    from physical_bias_on_sparse_matching_chains import prepare_physical_draw
    body, native_rows = miniature(2, {})

    @lru_cache(maxsize=2)
    def stage(label):
        return GrowingParityStage(body.stage, {(0, 1): label[0]}, copies=2)

    masses = [stage(bytes((i,))).exact_count() for i in range(2)]
    raw_bit = local.registers[0][0]-1
    maximum = lambda r: bytes(((local.draw(r) >> raw_bit) & 1,))
    assert sum((local.unrank(i) >> raw_bit) & 1 for i in range(local.count)) == local.count//2
    assert max(masses) < 2*min(masses)
    law = UniformMaximumCorrection(1, maximum, lambda _: True, 8)
    sampler = prepare_physical_draw(law, stage, body)
    orientations = set()
    for _ in range(12):
        word, colors = sampler(rng)
        assert len(colors) == (body.stage.base.spacer+1)*len(native_rows) and set(colors) <= {0, 1, 2}
        assert set(word) == {abs(v) for row in native_rows for v in row}
        orientations.add(word[4] ^ word[9])
    assert orientations == {0, 1}
    return len(masks)*2*local.count, 48*comb(registers+2, 3), len(native_rows), 12


def invalid(rng):
    n, specs = reciprocal_specs(2, unequal_offset=True)
    rows, _, _, _ = flat_input(n, specs, rng)
    assert UnlabelledAdditions(rows).count == 0
    # Repeated argument pairs with two low outputs lie beyond the lookup criterion.
    rows, _, _, _ = flat_input(4, [((0, 1, 2), (old.IDENTITY,)*3),
                                  ((0, 1, 3), (old.IDENTITY,)*3)], rng)
    for bad in (rows, rows[:-1], rows + [rows[0]]):
        try:
            UnlabelledAdditions(bad)
        except ValueError:
            continue
        raise AssertionError("unsupported or malformed addition print was accepted")
    return 4


if __name__ == "__main__":
    rng = Random(271984)
    print("frame presentations, linear parts and literal corner scores", presentations())
    print("alternative local named witnesses and private-name changes", equivalent_local_covers(rng))
    print("linear circuits and random Pasch witnesses", linear_sources(rng))
    print("reciprocal cycles, implication clauses, exhaustive switches and named witnesses",
          reciprocal_controls(rng))
    print("original shuffled expanders (side, packets, bits, rows, conflicts, branches, exponent)",
          original_expanders())
    print("balanced literal scores, registered program rows, miniature rows and draws", physical_order(rng))
    print("zero-count and recognition-scope controls", invalid(rng))
