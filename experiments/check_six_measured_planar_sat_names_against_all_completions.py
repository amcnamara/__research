"""Independently enumerate measured six-name exterior sections on the original SAT prints."""

from collections import Counter, defaultdict

from check_direction_basis_choices_on_original_planar_sat_words import (
    acquired, affine_span, different_basis, measurement, original_cost, physical_name, respects, xor_rows,
)
from exchanging_equally_measured_sites_on_a_planar_sat_word import exchanged_exterior
from repairing_measured_named_planar_sat_words import MeasuredNativeRepair


def pivot_minimum(native, exterior):
    """Optimize each received original ternary pivot independently at a fixed exterior."""
    values = {v: 1 ^ ((exterior >> i) & 1) for i, v in enumerate(native.sites)}
    pivots = set(native.checks.pivots)
    counts = defaultdict(lambda: [0, 0])
    for row in native.source:
        head, = [lit for lit in row if abs(lit) in pivots]
        tail = [lit for lit in row if lit != head]
        if all(values[abs(lit)] == int(lit < 0) for lit in tail):
            counts[abs(head)][int(head < 0)] += 1
    return sum(min(pair) for pair in counts.values())


def audit(decorated):
    layout = acquired(decorated)
    native, ref = layout.reader.native, layout.ref
    first, second = min(tuple(sorted(edge)) for edge in layout.graph.edges())
    groups = first, second
    moving = tuple(v for g in groups for v, _ in layout.choices[g])
    assert len(set(moving)) == 6

    base = layout.fixed
    for group, signed in layout.mixed.items():
        for v, sign in signed:
            base |= sign << v
    anchors = []
    physical = {}
    for v in range(ref.sites):
        name = physical_name(native, v)
        value = ((base >> v) & 1) ^ 1 ^ int(name < 0)
        physical[abs(name)] = value
        if not (ref.pinned >> v) & 1 and v not in moving:
            anchors.append(((abs(name),), value))

    sections = []
    for mask in range(64):
        exterior = base
        values = physical.copy()
        for j, v in enumerate(moving):
            if mask >> j & 1:
                exterior ^= 1 << v
                values[abs(physical_name(native, v))] ^= 1
        assert respects(values, anchors)
        sections.append((exterior, values, pivot_minimum(native, exterior)))
    pairs = [measurement(native, layout.choices[g][:2], 1) for g in groups]
    spins = [measurement(native, layout.mixed[g], 0) for g in groups]
    cross = measurement(native, [layout.choices[g][0] for g in groups], 1)
    fix_bad = measurement(native, (layout.choices[first][0],), 1)
    same = cross[0], cross[1] ^ 1
    tests = (
        ('two choices', [*pairs, *spins], {0: 1, 2: 2, 4: 1}, 1),
        ('crossing', [*pairs, *spins, cross], {2: 2}, 1),
        ('equal choices', [*pairs, *spins, same], {0: 1, 4: 1}, 1),
        ('both bad', [*pairs, *spins, same, fix_bad], {4: 1}, 1),
        ('one free spin', [*pairs, xor_rows(*spins)], None, 2),
        ('inconsistent', [*pairs, *spins, cross, same], {}, 0),
    )
    native_words = {}
    presentations = 0
    for label, core, target, spin_count in tests:
        selected = [(word, score) for word, vals, score in sections if respects(vals, core)]
        histogram = Counter(cost for _, cost in selected)
        if target is not None:
            assert dict(histogram) == target
        rows = [*anchors, *core]
        # Add a cancelling occurrence pair to one signed observation before mixing rows.
        v = abs(physical_name(native, moving[-1]))
        alt = different_basis([*rows[:-1], ((*rows[-1][0], v, v), rows[-1][1])], 1709)
        assert affine_span(rows) == affine_span(alt)
        presentations += 2
        if not selected:
            for equations in (rows, alt):
                try:
                    MeasuredNativeRepair(layout.reader, layout.pins, equations)
                except ValueError as exc:
                    assert 'contradict' in str(exc)
                else:
                    raise AssertionError("an impossible signed subcube was accepted")
            continue

        a = MeasuredNativeRepair(layout.reader, layout.pins, rows)
        b = MeasuredNativeRepair(layout.reader, layout.pins, alt)
        assert a.fiber.logical_count == b.fiber.logical_count == spin_count
        assert a.repair() == b.repair()
        parities = set()
        for source, optimum_at_source in selected:
            if source not in native_words:
                cost, word = native.complete(source)
                assert cost == original_cost(native, word) == optimum_at_source
                native_words[source] = word
            assert respects(native_words[source], rows) and respects(native_words[source], alt)
            ref_parities = tuple((source & ref.bundles[g]).bit_count() % 2 for g in groups)
            parities.add(ref_parities)
            one, two = a.repair(source), b.repair(source)
            assert one == two
            repaired, changes = exchanged_exterior(a, one)
            assert exchanged_exterior(b, two) == (repaired, changes)
            eligible = [score for x, score in selected
                        if all(not ((x ^ source) & ref.bundles[g]).bit_count() % 2 for g in groups)]
            if label == 'equal choices':
                assert (min(eligible), pivot_minimum(native, repaired)) == (0, 4)
                assert not changes and repaired == one.word
                best, = [x for x, score in selected if score == 0]
                assert (best ^ repaired).bit_count() == 4
            else:
                assert any(x == repaired and score == min(eligible) for x, score in selected)
        assert len(parities) == spin_count
        if label == 'two choices':
            before = a.repair()
            assert pivot_minimum(native, before.word) == 4
            bad_source = before.word ^ (1 << moving[-1])
            try:
                a.repair(bad_source)
            except ValueError as exc:
                assert 'exclude' in str(exc)
            else:
                raise AssertionError("an incompatible prescribed spin was accepted")
        print('signed six-name subcube', decorated, label, sorted(histogram.items()), 'free spin states', spin_count)
    try:
        MeasuredNativeRepair(layout.reader, layout.pins,
                             [((abs(native.mapping[native.checks.pivots[0]]),), 0)])
    except ValueError as exc:
        assert 'outside the received exterior' in str(exc)
    else:
        raise AssertionError("a pivot was treated as an exterior site")
    print('original sections, equivalent presentations, scored complete words, literal rows',
          decorated, len(sections), presentations, len(native_words), len(native_words) * len(native.printed), flush=True)


if __name__ == '__main__':
    audit(False)
    audit(True)
