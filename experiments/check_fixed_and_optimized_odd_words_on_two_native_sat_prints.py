"""Score the same actual odd exterior with center pivots and with each pivot optimized."""

from hashlib import sha256
from itertools import permutations
from random import Random
from struct import pack

from check_positive_noise_on_shared_odd_right_labels import actual_stars, diagnostic_tuple
from check_sat_loss_at_five_row_junctions import print_native
from numbering_and_sibling_pairs_on_both_native_sat_printers import record_from_native
from odd_right_labels_for_conditioned_folded_sat_queries import SharedRightCharacters, folded_right_bit, project
from optimized_pivot_prices_for_odd_sat_characters import minority_word, numbered_fixed_exterior_pair, signed_cycle
from replaying_cut_orientations_on_the_numbered_folded_quotient import lift_literal_word


def satisfiable_diagonal():
    one = [tuple(-v for v in row) for row in signed_cycle(11, 11, "minority")]
    rows = one+[tuple((abs(v)+33)*(1 if v > 0 else -1) for v in row) for row in one]
    center = minority_word(rows)
    assert set(center.values()) == {1}
    assert all(any(v < 0 for v in row) for row in rows)  # The all-zero old witness.
    scopes = [(1, 12, 23), (34, 45, 56)]
    assert all(tuple(-v for v in scope) in rows for scope in scopes)
    model = SharedRightCharacters(rows, center)
    labels = model.right_labels(scopes)
    domain = sum(1 << v for v in range(64) if v & 7 != 7 and v >> 3 != 7)
    assert (labels, domain, 3) == diagnostic_tuple(2)
    return labels, domain, 3


def literal_loss(clauses, word):
    assert word.keys() == {abs(v) for row in clauses for v in row}
    return sum(not any(word[abs(v)] ^ (v < 0) for v in row) for row in clauses)


def inspect(numbered, exterior, pinned, seed):
    rng = Random(seed)
    frame = {v: rng.getrandbits(1) for v in sorted(exterior.keys() | pinned.keys())}
    printed = []
    for row in numbered:
        signed = tuple(-v if frame.get(abs(v), 0) else v for v in row)
        start = rng.randrange(3)
        printed.append(signed[start:]+signed[:start])
    rng.shuffle(printed)
    emitted = {v: b ^ frame[v] for v, b in exterior.items()}
    optimized = numbered_fixed_exterior_pair(printed, emitted)

    # A separate fixed-pivot comparator can see the old bank map. The optimizer never receives it.
    source, decorated = record_from_native(printed)
    identity = {abs(v): abs(v) for row in printed for v in row}
    fixed = []
    for flip in (0, 1):
        base = {v: b ^ flip for v, b in emitted.items()} | {v: b ^ frame[v] for v, b in pinned.items()}
        paid = literal_loss(source.rows, base)
        fixed.append(lift_literal_word(printed, source.rows, decorated, identity, base, paid))
    for flip in (0, 1):
        for word, cost in (fixed[flip], optimized[flip]):
            assert all(word[v] == bit ^ flip for v, bit in emitted.items())
            assert literal_loss(printed, word) == cost
        assert optimized[flip][1] <= fixed[flip][1]
    digest = sha256(b"".join(pack("<iii", *row) for row in printed)).hexdigest()[:16]
    word_hashes = tuple(sha256(bytes(w[v] for v in sorted(w))).hexdigest()[:12]
                        for w, _ in (*fixed, *optimized))
    return (len(printed), digest, tuple(c for _, c in fixed),
            tuple(c for _, c in optimized), word_hashes)


def sampled(noise_bits):
    records = []
    def receive(numbered, exterior, pinned):
        records.append(inspect(numbered, exterior, pinned, 619781+len(numbered)))
    report = actual_stars(noise_bits, diagnostic=satisfiable_diagonal(), inspect_numbered=receive)
    assert report[:2] == (63, 3780)
    assert records[0][2:4] == records[1][2:4]
    assert records[0][2] == (report[3], report[3])
    return records


def selected_atoms():
    """Make legal (g,h) queries with eight equal and seven opposed slots in each bank."""
    labels, domain, target = satisfiable_diagonal()
    names, bits, stars = {}, {}, []
    rng = Random(619782)
    for coordinates in permutations(range(3), 2):
        projection = {y: project(y, coordinates) for y in range(64) if domain & (1 << y)}
        for f in range(1, 8):
            star, used = [], set()
            for table in (f, f ^ 15):
                optional = sum(1 << y for y, z in projection.items() if table & (1 << z))
                eligible = [y for y in labels if optional & (1 << y)]
                assert 0 < len(eligible) < len(labels)
                forced = domain ^ optional
                forced_parity = sum((forced >> y) & 1 for y in labels) % 2
                for index in range(15):
                    difference = int(index >= 8)
                    noise = (1 << eligible[0]) if difference ^ forced_parity else 0
                    assert noise & ~optional == 0
                    while True:
                        first = rng.getrandbits(64) & domain
                        masks = first, first ^ forced ^ noise
                        addresses = [min(mask, domain ^ mask) for mask in masks]
                        if (not folded_right_bit(labels, domain, first) and len(set(addresses)) == 2
                                and used.isdisjoint(addresses)):
                            break
                    used.update(addresses)
                    pair = []
                    for mask, address in zip(masks, addresses, strict=True):
                        site = names.setdefault(address, len(names)+1)
                        value = folded_right_bit(labels, domain, address)
                        assert bits.setdefault(site, value) == value
                        pair.append(site if mask == address else -site)
                    assert [bits[abs(v)] ^ (v < 0) for v in pair] == [0, difference]
                    star.append(tuple(pair))
            assert len(used) == 60
            stars.append((star, (f >> target) & 1))
    return bits, stars


def selected(bits, stars, quotas, paired=True):
    # Flipping both true masks preserves their difference and both unsigned folded addresses.
    ordinary, pins = [], {}
    for star, center_bit in stars:
        for partner in range(2 if paired else 1):
            pivot = len(bits)+len(pins)+1
            pins[pivot] = center_bit
            for index, (a, b) in enumerate(star):
                bank, slot = divmod(index, 15)
                switch = partner ^ int(quotas[bank] <= slot < 8)
                ordinary.append((pivot if bank == 0 else -pivot, -a if switch else a, -b if switch else b))
    reports = []
    for decorated in (False, True):
        _, _, blocks = print_native(ordinary, decorated)
        numbered = [row for block in blocks for row in block]
        reports.append(inspect(numbered, bits, pins, 619783+len(numbered)))
    assert reports[0][2:4] == reports[1][2:4]
    return ordinary, reports


if __name__ == "__main__":
    for exponent, pair in ((2, (360, 311)), (3, (248, 243)), (25, (0, 0))):
        records = sampled(exponent)
        for record in records:
            print("sampled rate 2^-", exponent, *record)
            assert record[2:4] == tuple((cost, cost) for cost in pair)
        if exponent == 2:
            assert 32*records[0][3][0] < 3*3780 < 32*records[0][2][0]
        elif exponent == 25:
            assert records[0][2:4] == ((0, 0), (0, 0))
    bits, stars = selected_atoms()
    assert len(stars) == 42
    previous = None
    for quotas, paired, expected in (((7, 1), True, ((336, 336), (84, 84))),
                                     ((4, 4), True, ((336, 336), (336, 336))),
                                     ((7, 5), False, ((294, 42), (210, 42)))):
        ordinary, records = selected(bits, stars, quotas, paired)
        for record in records:
            print("selected quotas and sign pairing", quotas, paired, *record)
        assert records[0][2:4] == expected
        geometry = [tuple(map(abs, row)) for row in ordinary]
        pair_parities = [int(a < 0) ^ int(b < 0) for _, a, b in ordinary]
        if paired and previous is not None:
            assert previous == (geometry, pair_parities)
        previous = geometry, pair_parities
