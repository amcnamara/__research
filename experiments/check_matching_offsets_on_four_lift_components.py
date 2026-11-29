"""Literal, projected and full native tests for matching constraints across clean components."""

from collections import Counter
from itertools import combinations, product
from random import Random

from affine_product_side_search import solve_rows
from check_matching_errors_in_four_lift_quartets import encoded_rows, native_scores
from matching_errors_in_four_lift_quartets import ReceivedFourLift
from matching_offsets_on_four_lift_components import (
    MatchingOffsets, affine_words, location_basis, odd_address, odd_address_constant, parity)


def local_identities():
    singles = pairs = 0
    for present in (0x69, 0x96):
        labels = [t for t in range(8) if present & (1 << t)]
        for rhs in range(256):
            if rhs & ~present or not parity(rhs):
                continue
            constant = odd_address_constant(present, rhs)
            for d in range(8):
                vertical = {t: ((rhs >> t) & 1) ^ parity(t & d) for t in labels}
                minority, = [t for t in labels if vertical[t] != (sum(vertical.values()) > 2)]
                assert odd_address(constant, d) == minority
                singles += 1
    # For the shared site, verify directly using the majority of each local table.
    tables = []
    for present in (0x69, 0x96):
        labels = [i for i in range(8) if present & (1 << i)]
        for outlier, complement in product(labels, range(2)):
            rhs = (1 << outlier) ^ (present if complement else 0)
            tables.append((labels, rhs, odd_address_constant(present, rhs) & 1))
    for (left, b, c), (right, f, g), d in product(tables, tables, range(32)):
        dl, dr = d & 7, (d & 1) | ((d >> 2) & 6)
        def shared(labels, rhs, differences):
            vals = [((rhs >> t) & 1) ^ parity(t & differences) for t in labels]
            return next(t & 1 for t, v in zip(labels, vals) if v != (sum(vals) > 2))
        different = shared(left, b, dl) != shared(right, f, dr)
        assert different == (c ^ g ^ parity(dl & 6) ^ parity(dr & 6))
        pairs += 1
    return singles, pairs


def positive_base(k):
    base, marks = [], {}
    for i in range(k):
        x, y, z, z_other, a, g, h, c, leaf, c1, c2, b3, b4 = (
            13 * i + t for t in range(13))
        for key in ((x, y, z), (13 * ((i + 1) % k), y, z_other), (a, y, c1),
                    (x, g, c2), (x, b3, h), (x, b4, c)):
            base.append((key, (i + len(base)) % 2))
        marks[len(base)] = 0
        base.append(((leaf, g, h), i % 2))
        marks[len(base)] = 1
        base.append(((a, g, c), (i + 1) % 2))
    return base, marks


def pasch_base(k):
    base, marks, modules = [], {}, []
    for i in range(k):
        current = []
        for m in range(6):
            module = [[90 * i + 15 * m + 5 * shore + t for t in range(5)]
                      for shore in range(3)]
            if i and m == 0:
                module[0][4] = modules[-1][0][0][3]
            current.append(module)
            for a, b in product(range(5), repeat=2):
                if a != b:
                    base.append(((module[0][a], module[1][b], module[2][(2*b-a) % 5]), 0))
        modules.append(current)
        uses = Counter()
        for a, b in product(range(2), repeat=2):
            sub = (a, 2 + b, 4 + (a ^ b))
            key = tuple(current[m][shore][uses[m]] for shore, m in enumerate(sub))
            uses.update(sub)
            marks[len(base)] = 0
            base.append((key, 0))
    return base, marks, modules


def signed_input(base, marks, seed, scrambled=True):
    rng = Random(seed)
    n = 2 * (1 + max(max(key) for key, _ in base))
    switch = rng.getrandbits(n)
    rows, planted = encoded_rows(base, switch, rng,
                                 lambda group, j, sites: marks.get(group) == j)
    labels = list(range(1, n + 1))
    order = list(range(len(rows)))
    if scrambled:
        rng.shuffle(labels)
        rng.shuffle(order)
    signed = []
    for i in order:
        row = [labels[abs(v) - 1] * (1 if v > 0 else -1) for v in rows[i]]
        if scrambled:
            rng.shuffle(row)
        signed.append(tuple(row))
    # Verify the original rows are proper, linear, connected, and admit the same planting.
    used_pairs, used_sites, odd_sites = set(), set(), set()
    components = {abs(v): abs(v) for row in signed for v in row}
    def root(x):
        while x != components[x]:
            components[x] = components[components[x]]
            x = components[x]
        return x
    marked = set(planted)
    for i, row in enumerate(rows):
        truth = [((switch >> (abs(v)-1)) & 1) ^ (v < 0) for v in row]
        assert sum(truth) > 0 and (sum(truth) % 2 == 0) == (i in marked)
    actual_errors = {j for j, i in enumerate(order) if i in marked}
    for i, row in enumerate(signed):
        sites = sorted(abs(v) for v in row)
        pairs = set(combinations(sites, 2))
        assert len(pairs) == 3 and pairs.isdisjoint(used_pairs)
        used_pairs.update(pairs)
        used_sites.update(sites)
        for v in sites[1:]:
            components[root(v)] = root(sites[0])
        if i in actual_errors:
            assert odd_sites.isdisjoint(sites)
            odd_sites.update(sites)
    assert len({root(v) for v in used_sites}) == 1
    return ReceivedFourLift(signed), actual_errors, labels, switch


def corrected_rhs_feasible(received, errors):
    masks = []
    for i in range(received.size):
        a, b, c = received.letters[3*i:3*i+3]
        masks.append(((1 << (a >> 1)) | (1 << (b >> 1)) | (1 << (c >> 1)),
                      1 ^ ((a ^ b ^ c) & 1) ^ (i in errors)))
    return solve_rows(masks, len(received.names)) is not None


def positive_controls():
    result = []
    for k in (3, 17, 96):
        received, planted, _, _ = signed_input(*positive_base(k), 84731 + k)
        analyzer = MatchingOffsets(received)
        try:
            received.corrected_errors()
        except ValueError as exc:
            assert "crosses clean" in str(exc)
        else:
            raise AssertionError("the clean differences alone should leave ambiguity")
        origin, clean = analyzer.local_space(require_matching=False)
        assert len(location_basis(origin, clean, analyzer.packed_addresses)) == k
        assert len(analyzer.directions) == 1 and not analyzer.locations
        (errors, word, loss), = analyzer.matching_witnesses()
        assert set(errors) == planted and len(errors) == 2*k and loss <= 2*k < 3*received.size/32
        full = [native_scores(received, word, decorated) for decorated in (False, True)]
        assert [v for _, v in full] == [loss, loss]
        result.append((k, received.size, len(errors), loss, sum(m for m, _ in full)))
    return result


def pasch_controls():
    totals = []
    for k in (1, 2):
        base, marks, modules = pasch_base(k)
        received, planted, labels, switch = signed_input(base, marks, 33173 + k)
        analyzer = MatchingOffsets(received)
        assert not analyzer.matching and len(analyzer.locations) == 5*k
        try:
            analyzer.global_affine_space()
        except ValueError as exc:
            assert "genuinely quadratic" in str(exc)
        else:
            raise AssertionError("the three contrasts have a nonzero mixed term")
        checks = analyzer.base_checks()
        site_to_fiber = {v: i for i, pair in enumerate(received.fibers) for v in pair}
        valid = direct = 0
        positives = []
        for j, d in enumerate(affine_words(analyzer.origin, analyzer.locations)):
            predicted = True
            for block in modules:
                offsets = []
                for module in block:
                    i = module[0][0]
                    f = site_to_fiber[labels[2*i]]
                    offsets.append(((d >> f) ^ (switch >> (2*i)) ^ (switch >> (2*i+1))) & 1)
                contrasts = [offsets[2*l] ^ offsets[2*l+1] for l in range(3)]
                predicted &= sum(contrasts) <= 1
            high = analyzer.high_bits(d)
            feasible = all(not parity(v & high) for v in checks)
            assert predicted == feasible
            errors = set(analyzer.errors(d))
            if k == 1 or j % 61 == 0:
                assert corrected_rhs_feasible(received, errors) == predicted
                direct += 1
            if feasible:
                valid += 1
                if len(positives) < 2:
                    positives.append(errors)
        assert valid == 16**k
        assert corrected_rhs_feasible(received, planted)
        printed = 0
        for errors in positives:
            word, loss = received.witness(errors)
            for decorated in (False, True):
                count, native = native_scores(received, word, decorated)
                assert native == loss <= len(errors) < 3*received.size/32
                printed += count
        totals.append((k, 32**k, valid, direct, printed))
    return totals


def gauge_control():
    base, marks = [], {}
    for i in range(3):
        for typ, key in enumerate(((i, 3+i, 6+i), (i, 3+(i+1)%3, 6+(i+2)%3))):
            marks[len(base)] = 3 * typ
            base.append((key, typ))
    received, _, _, _ = signed_input(base, marks, 29418)
    analyzer = MatchingOffsets(received)
    all_ones = (1 << len(received.fibers)) - 1
    checks = analyzer.base_checks()
    assert len(checks) == 1
    d, free = analyzer.global_affine_space()
    assert analyzer.errors(d) == analyzer.errors(d ^ all_ones)
    assert not parity(checks[0] & analyzer.high_bits(d))
    assert parity(checks[0] & analyzer.high_bits(d ^ all_ones))
    assert len(free) + 1 == len(analyzer.directions)
    candidates = list(analyzer.matching_witnesses())
    assert len(candidates) == 2**len(analyzer.locations)
    return len(candidates)


def four_odd_control():
    base, marks, seen = [], {}, set()
    for x, y in product(range(2), repeat=2):
        key = (x, 2+y, 4+(x^y))
        bits = [int(i in seen) for i in key]
        seen.update(key)
        marks[len(base)] = 2*bits[0] + bits[1]
        base.append((key, sum(bits) % 2))
    rows, _ = encoded_rows(base, 1371, Random(4750), lambda g, j, sites: j == marks[g])
    fibers = [(i, i+1) for i in range(1, 13, 2)]
    counts = []
    for changed in (False, True):
        source = [(-r[0], *r[1:]) if changed and i < 4 else r for i, r in enumerate(rows)]
        analyzer = MatchingOffsets(ReceivedFourLift(source, fibers))
        solutions = analyzer.global_affine_space()
        counts.append(sum(1 for _ in analyzer.matching_witnesses()))
        assert (solutions is None) == changed
        assert counts[-1] == (0 if changed else 2**len(analyzer.locations))
    return counts


if __name__ == "__main__":
    print("Single and adjacent odd-quartet equations:", local_identities(), flush=True)
    print("Matching-identified native sources (k, rows, errors, loss, printed):",
          positive_controls(), flush=True)
    print("Mixed Pasch blocks (k, local, feasible, independent raw tests, printed):",
          pasch_controls(), flush=True)
    print("All-odd six-group gauge alternatives:", gauge_control())
    print("All-odd four-group feasible alternatives before and after a sign change:",
          four_odd_control())
