"""Check pinned decoded vote samples and absolute counts against microscopic row sums."""

from fractions import Fraction as F
from functools import cache
from itertools import product
from math import prod
from random import Random

from check_recovering_signed_five_row_paths import literal_loss, scramble
from check_sampling_decoded_balanced_vote_layers import components, signed_fixture
from check_sat_loss_at_five_row_junctions import print_native
from conditional_vote_chart_counts import (
    best_component_baseline, component_interval, draw_from_baseline, raw_interval, restricted_chart,
)
from conditioning_decoded_vote_layers import ConditionalVoteLaw, row_fiber
from parity_scores_at_five_row_junctions import COLD


@cache
def literal_table(decorated, private_pins):
    """Sum t^loss over private bits by evaluating every printed ternary clause."""
    anchor, last, blocks = print_native([(1, 2, 3)], decorated)
    held = {anchor + offset: bit for offset, bit in private_pins}
    free = [name for name in range(anchor + 1, last + 1) if name not in held]
    # One truth-table column per native name, indexed by the free private assignment.
    domain = (1 << (1 << len(free))) - 1
    columns = {name: domain * bit for name, bit in held.items()}
    for i, name in enumerate(free):
        run = 1 << i
        periods = domain // ((1 << (2 * run)) - 1)
        columns[name] = periods * (((1 << run) - 1) << run)
    table = {}
    for truth, root in product(range(8), (0, 1)):
        for i in range(3):
            columns[i + 1] = domain * ((truth >> i) & 1)
        columns[anchor] = root * domain
        bins = [domain]
        for row in blocks[0]:
            failed = domain
            for lit in row:
                failed &= (domain ^ columns[lit]) if lit > 0 else columns[-lit]
            # bins[k] indexes all assignments with exactly k violations so far.
            updated = [0] * (len(bins) + 1)
            for k, bucket in enumerate(bins):
                updated[k] |= bucket & (domain ^ failed)
                updated[k + 1] |= bucket & failed
            bins = updated
        assert sum(bucket.bit_count() for bucket in bins) == 1 << len(free)
        table[truth, root] = sum(bucket.bit_count() * COLD**k for k, bucket in enumerate(bins)
                                 if bucket)
    return table


def raw_bit(word, name):
    return (word >> (name - 1)) & 1


def absolute_mass(law, pins):
    """Use unpinned H only on intact rows and literal enumeration on every affected row."""
    anchor = max(law.names) + 1
    width = 10 + 3 * law.decorated
    touched = {}
    for name, bit in pins.items():
        if name > anchor:
            row, offset = divmod(name - anchor - 1, width)
            touched.setdefault(row, []).append((offset + 1, bit))
    rows = {row: literal_table(law.decorated, tuple(sorted(fixed)))
            for row, fixed in touched.items()}
    raw_pins = {name: bit for name, bit in pins.items() if name < anchor}
    roots = (pins[anchor],) if anchor in pins else (0, 1)
    total = 0
    for word in range(1 << law.size):
        if any(raw_bit(word, name) != bit for name, bit in raw_pins.items()):
            continue
        counts = list(law.histogram(word))
        truths = {}
        for row in touched:
            truth = sum((raw_bit(word, abs(lit)) ^ (lit < 0)) << j
                        for j, lit in enumerate(law.clauses[row]))
            counts[truth.bit_count()] -= 1
            truths[row] = truth
        intact = law.integer_mass(counts)
        total += intact * sum(prod(table[truths[row], root] for row, table in rows.items())
                              for root in roots)
    return total * law.unit**(len(law.clauses) - len(rows))


def criterion_controls(law):
    """Compare the chart finder with every subset of each free connected component."""
    accepted = absent = boundary = 0
    for values in product((None, 0, 1), repeat=law.size):
        pins = {name: bit for name, bit in zip(law.names, values) if bit is not None}
        free = {i for i, bit in enumerate(values) if bit is None}
        free_mask = sum(1 << i for i in free)
        parts = components(free_mask, law.gases[0].ports)
        eligible = []
        for index, g in enumerate(law.centers):
            if any(raw_bit(g, name) != bit for name, bit in pins.items()):
                continue
            valid = True
            tied = False
            for part in parts:
                mask = part
                while mask:
                    y = g ^ mask
                    distances = [(y ^ h).bit_count() for h in law.centers]
                    valid &= distances[index] == min(distances)
                    tied |= distances.count(min(distances)) > 1 and distances[index] == min(distances)
                    mask = (mask - 1) & part
            if valid:
                eligible.append(index)
                boundary += tied
        found = restricted_chart(law, pins)
        if eligible:
            assert found is not None and found[0] in eligible and set(found[1]) == free
            accepted += 1
        else:
            assert found is None
            absent += 1
    assert accepted and absent and boundary
    return accepted, absent, boundary


def best_cost_controls(decorated):
    """Price each eligible center independently, including extra unpinned raw sites."""
    law = ConditionalVoteLaw(signed_fixture(3), decorated)
    comparisons = 0
    for values in product((None, 0, 1), repeat=law.size):
        pins = {name: bit for name, bit in zip(law.names, values) if bit is not None}
        free = [name for name in law.names if name not in pins]
        candidates = []
        for index, center in enumerate(law.centers):
            matched = {name for name, bit in pins.items() if raw_bit(center, name) == bit}
            host = sum(1 << (name-1) for name in law.names if name not in matched)
            parts = components(host, law.gases[index].ports)
            # Flipping an entire component gives the most stringent distance test.
            for part in parts:
                word = center ^ part
                if (word ^ center).bit_count() > min((word ^ h).bit_count() for h in law.centers):
                    break
            else:
                candidates.append((index, matched, parts))
        for extra in ((), tuple(free[::2])):
            charged = sum(1 << (name-1) for name in pins.keys() | set(extra))
            scores = [(max(((part & charged).bit_count() for part in parts), default=0),
                       -len(matched), index) for index, matched, parts in candidates]
            baseline, cost = best_component_baseline(law, pins, extra_sites=extra)
            if scores:
                assert baseline is not None
                assert (cost, -len(baseline[2]), baseline[0]) == min(scores)
            else:
                assert baseline is None and cost == len(pins) + len(extra)
            comparisons += 1
    return comparisons


def renamed_pins(pins, rename):
    return {abs(rename(name)): bit ^ (rename(name) < 0) for name, bit in pins.items()}


def check_interval(law, pins, expected, epsilon, *, exact=False):
    lo, hi = law.partition_interval(epsilon, pins=pins)
    assert 0 < lo <= expected <= hi <= (1 + epsilon) * lo
    if exact:
        assert lo == hi == expected


def microscopic_controls(decorated):
    source = signed_fixture(3)
    law = ConditionalVoteLaw(source, decorated, verify_gap=True)
    width = 10 + 3 * decorated
    anchor = max(law.names) + 1
    first = literal_table(decorated, ())
    for (truth, root), value in first.items():
        assert value == law.unit * law.weights[truth.bit_count()]
    checked = len(first)
    for offset, bit in product(range(1, width + 1), (0, 1)):
        observed = literal_table(decorated, ((offset, bit),))
        for (truth, root), full_weight in first.items():
            literal_values = tuple((truth >> j) & 1 for j in range(3))
            mask = 1 << (offset - 1)
            probability = F(1, 2) if offset == width else row_fiber(
                decorated, literal_values, root, mask, bit * mask)[0]
            assert probability * full_weight == observed[truth, root]
            checked += 1
    center = law.centers[0]
    all_raw = {v: raw_bit(center, v) for v in law.names}
    pins_on_path = {anchor + 1: 1, anchor + 2: 0, anchor + 3: 1}
    if decorated:
        pins_on_path[anchor + 4] = 0
    # The second-row helper and first-row decoration/endpoint are distinct private names.
    mixed = {1: all_raw[1], 3: all_raw[3], anchor: 1, **pins_on_path,
             anchor + width: 1, anchor + width + 3: 0}
    all_private = {anchor + j: int(j % 3 == 0) for j in range(1, width + 1)}
    fixed = {**all_raw, anchor: 0, **all_private}
    cases = ({}, {anchor: 0}, {anchor + width: 1}, {1: all_raw[1]},
             {**all_raw, anchor: 1}, pins_on_path, mixed, fixed)
    masses = [absolute_mass(law, pins) for pins in cases]
    assert 2*masses[1] == 2*masses[2] == masses[0]
    expected = masses[-1]
    # With every raw bit, the anchor, and one whole private path fixed, that row is one atom.
    _, _, blocks = print_native(source, decorated)
    energy = literal_loss(blocks[0], fixed)
    first_truths = sum(all_raw[abs(v)] ^ (v < 0) for v in source[0])
    counts = list(law.histogram(center))
    counts[first_truths] -= 1
    assert expected == COLD**energy * law.unit**(len(source)-1) * law.integer_mass(counts)

    rng = Random(941 + decorated)
    printed, rename = scramble(source, decorated, rng)
    recovered = ConditionalVoteLaw.from_printed(printed, verify_gap=True)
    names = {abs(lit) for row in printed for lit in row}
    intervals = draws = 0
    for pins, expected in zip(cases, masses):
        for sampler, evidence in ((law, pins), (recovered, renamed_pins(pins, rename))):
            check_interval(sampler, evidence, expected, F(1, 5))
            intervals += 1
    for pins, expected in ((mixed, masses[-2]), (fixed, masses[-1])):
        check_interval(law, pins, expected, F(1, 1 << 700), exact=True)
        intervals += 1
        for sampler, evidence, domain in ((law, pins, range(1, max(law.names)+2+width*len(source))),
                                           (recovered, renamed_pins(pins, rename), names)):
            for _ in range(2):
                sample = sampler.sample_exact(rng, pins=evidence)
                assert set(sample) == set(domain) and set(sample.values()) <= {0, 1}
                assert all(sample[v] == bit for v, bit in evidence.items())
                draws += 1
    # Exhaust the two isolated free sites independently, with agreed and opposed
    # source pins among the other two shores and evidence on two distinct paths.
    two_shores = {name: raw_bit(center, name) ^ (name == 1) for name in (1, 2, 3, 4)}
    # These two path observations involve different isolated free sites (5 and 6).
    end = 1 + 2 * (3 + decorated)
    left = {anchor + end: 0}
    right = {anchor + 2*width + end: 0}
    isolated = two_shores | left | right
    expected = absolute_mass(law, isolated)
    check_interval(law, isolated, expected, F(1, 5), exact=True)
    # Integrating the common anchor separately in the two factors would give this wrong product.
    assert expected * absolute_mass(law, two_shores) != (
        absolute_mass(law, two_shores | left) * absolute_mass(law, two_shores | right))
    intervals += 1
    # Exercise both the four-chart and the mismatched covered-baseline count directly.
    for raw_pins in ({1: all_raw[1]}, {v: all_raw[v] ^ (v == 1) for v in law.names[:-1]}):
        lo, hi = raw_interval(law, raw_pins, F(1, 4))
        assert 0 < lo <= absolute_mass(law, raw_pins) <= hi <= F(5, 4) * lo
        intervals += 1
    return checked, intervals, draws, criterion_controls(law)


def lifted_source():
    """A reproducible 18-site regular cover whose nearest-center gap is checked in full."""
    rng = Random(0)
    rows = []
    for row in signed_fixture(5):
        columns = []
        for lit in row:
            copies = [1, 2, 3]
            rng.shuffle(copies)
            columns.append([(1 if lit > 0 else -1)*(3*(abs(lit)-1) + copy) for copy in copies])
        rows.extend(zip(*columns))
    return rows


@cache
def lifted_law():
    return ConditionalVoteLaw(lifted_source(), verify_gap=True)


def larger_controls():
    law = lifted_law()
    g = law.centers[law.prefactors.index(max(law.prefactors))]
    # Agree on at least half of each shore, leaving a nonempty host in its Voronoi cell.
    pins = {v: raw_bit(g, v) for v in law.names if (v-1) % 6 < 3}
    found = restricted_chart(law, pins)
    assert found is not None and law.centers[found[0]] == g and len(found[1]) == 9
    assert restricted_chart(law, {}) is None
    mild = {1: raw_bit(g, 1)}
    assert restricted_chart(law, mild) is None
    anchor = max(law.names) + 1
    mild.update({anchor: 1, anchor + 10: 0})
    rng = Random(2183)
    for _ in range(2):
        word = law.sample_exact(rng, pins=mild)
        assert len(word) == anchor + 10*len(law.clauses)
        assert all(word[v] == bit for v, bit in mild.items())
    return len(law.clauses), law.size, law.degree, len(pins), 2


def disconnected_flips():
    law = lifted_law()
    center = law.centers[0]
    matched = {v: raw_bit(center, v) for v in law.names[:12]}
    forced = {v: 1 - raw_bit(center, v) for v in (13, 14, 16)}
    pins = matched | forced
    baseline, cost = best_component_baseline(law, pins)
    earlier, earlier_cost = best_component_baseline(law, matched)
    assert baseline[0] == earlier[0] == 0 and cost == 1 and earlier_cost == 0
    assert baseline[2] == matched and len(forced) == 3
    parts = components(sum(1 << i for i in baseline[1]), law.gases[0].ports)
    assert sorted(parts) == [1 << i for i in range(12, 18)]

    center_mass = law.integer_mass(law.histogram(center))
    odds = {}
    local_checks = 0
    for v in law.names[12:]:
        bit = raw_bit(center, v)
        opposite = law.integer_mass(law.histogram(center ^ (1 << (v-1))))
        odds[v] = F(opposite, center_mass)
        for value, exact in ((None, 1+odds[v]), (bit, 1), (1-bit, odds[v])):
            local_pins = matched if value is None else matched | {v: value}
            lo, hi = component_interval(law, 0, {v-1}, local_pins, F(1, 10))
            assert lo <= exact <= hi <= F(11, 10)*lo
            local_checks += 1

    free = [v for v in law.names if v not in pins]
    weights = {}
    for bits in product((0, 1), repeat=len(free)):
        raw = pins | dict(zip(free, bits))
        word = sum(bit << (v-1) for v, bit in raw.items())
        weight = law.integer_mass(law.histogram(word))
        assert weight == center_mass * prod(odds[v] for v in odds if raw[v] != raw_bit(center, v))
        weights[word] = weight
    exact = 2*law.unit**len(law.clauses)*sum(weights.values())
    lo, hi = raw_interval(law, pins, F(1, 10))
    assert lo <= exact <= hi <= F(11, 10)*lo
    extended = pins | {free[0]: raw_bit(center, free[0])}
    for cert, requested in ((baseline, pins), (earlier, extended)):
        draw = draw_from_baseline(law, requested, cert, Random(194))
        assert draw.keys() == set(law.names) and requested.items() <= draw.items()
        assert sum(bit << (v-1) for v, bit in draw.items()) in weights
    return len(forced), cost, local_checks, len(weights), 2


if __name__ == "__main__":
    for flag in (False, True):
        print("decorated, literal tables, count intervals, named draws, eligible/ineligible/tied charts",
              flag, *microscopic_controls(flag), flush=True)
    print("lifted source rows, raw sites, degree, agreeing pins, ordinary draws",
          *larger_controls(), flush=True)
    print("best component cost and tie comparisons across both printers",
          sum(best_cost_controls(flag) for flag in (False, True)), flush=True)
    print("separated forced flips, largest local count, local masses, full raw masses, draws",
          *disconnected_flips(), flush=True)
