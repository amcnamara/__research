"""Read the printed path edges and independently score both actual orientations of a supplied exterior."""

from collections import Counter, defaultdict
from hashlib import sha256
from struct import pack
from unittest.mock import patch

import check_fixed_and_optimized_odd_words_on_two_native_sat_prints as producer


def source_from_path_edges(printed):
    frequency = Counter(abs(v) for row in printed for v in row)
    anchor = max(frequency, key=frequency.get)
    layouts = [(step, per, len(printed)//per) for step, per in ((3, 19), (4, 25))
               if len(printed) % per == 0 and max(frequency)-anchor == (3*step+1)*(len(printed)//per)]
    assert len(layouts) == 1
    step, per, n = layouts[0]
    stride = 3*step+1
    edges = {}
    for i in range(n):
        last = anchor
        for j in range(3):
            target = anchor+i*stride+1+j*step
            edges[last, target] = (i, j)
            last = target
    signed = defaultdict(list)
    groups = []
    for row in printed:
        groups.append((max(map(abs, row))-anchor-1)//stride)
        raw = [v for v in row if abs(v) < anchor]
        if len(raw) != 1:
            continue
        internal = sorted((v for v in row if abs(v) >= anchor), key=abs)
        key = tuple(map(abs, internal))
        if key in edges:
            signed[edges[key]].append((raw[0], internal[0] > 0, internal[1] > 0))
    assert Counter(groups) == {i: per for i in range(n)}
    clauses = []
    for i in range(n):
        row = []
        for j in range(3):
            pair = signed[i, j]
            assert len(pair) == 2 and pair[0][0] == pair[1][0]
            assert {x[1:] for x in pair} == {(True, False), (False, True)}
            row.append(pair[0][0])
        clauses.append(tuple(row))
    return clauses, groups, set(frequency)


def inspect_words(printed, exterior, fixed, optimized, counts):
    raw, groups, sites = source_from_path_edges(printed)
    stars = defaultdict(list)
    for head, a, b in raw:
        assert abs(a) in exterior and abs(b) in exterior and abs(head) not in exterior
        stars[abs(head)].append((head, a, b))
    assert all(len(rows) == 30 and sum(head > 0 for head, _, _ in rows) == 15 for rows in stars.values())
    assert set(exterior) == {abs(v) for _, a, b in raw for v in (a, b)}
    costs = []
    changed = []
    for flip in (0, 1):
        for optimized_pivot, (word, price) in enumerate((fixed[flip], optimized[flip])):
            assert set(word) == sites and set(word.values()) == {0, 1}
            assert all(word[v] == bit ^ flip for v, bit in exterior.items())
            costs_by_row = [0]*len(raw)
            for row, group in zip(printed, groups, strict=True):
                if all(word[abs(v)] == int(v < 0) for v in row):
                    costs_by_row[group] += 1
            raw_failures = [int(all(word[abs(v)] == int(v < 0) for v in row)) for row in raw]
            assert costs_by_row == raw_failures and sum(raw_failures) == price
            for pivot, rows in stars.items():
                at_bits = [sum(bit == (head < 0) and word[abs(a)] == (a < 0) and word[abs(b)] == (b < 0)
                               for head, a, b in rows) for bit in (0, 1)]
                if optimized_pivot:
                    assert at_bits[word[pivot]] == min(at_bits)
                counts["fixed or optimized pivot checks"] += 1
            counts["exterior bits checked in full words"] += len(exterior)
            counts["complete private block minima"] += len(raw)
            counts["independent physical clause evaluations"] += len(printed)
            counts["full returned words"] += 1
        costs.append(optimized[flip][1])
        changed.append(sum(fixed[flip][0][v] != optimized[flip][0][v] for v in stars))
    actual = sha256(b"".join(pack("<iii", *row) for row in printed)).hexdigest()
    winner = min(range(2), key=costs.__getitem__)
    return len(stars), len(printed), actual, tuple(c for _, c in fixed), tuple(costs), winner, tuple(changed)


def observe(make_inputs, counts):
    # Observe the unchanged production call and its fixed comparator at their actual return.
    optimized_entry = producer.numbered_fixed_exterior_pair
    fixed_entry = producer.lift_literal_word
    received, fixed, out = [], [], []

    def optimized_call(printed, exterior):
        pair = optimized_entry(printed, exterior)
        received.append((printed, exterior, pair))
        return pair

    def fixed_call(*args):
        result = fixed_entry(*args)
        fixed.append(result)
        return result

    with patch.object(producer, "numbered_fixed_exterior_pair", optimized_call), \
            patch.object(producer, "lift_literal_word", fixed_call):
        make_inputs()
    assert len(received) == 2 and len(fixed) == 4
    for i, (printed, exterior, pair) in enumerate(received):
        out.append(inspect_words(printed, exterior, fixed[2*i:2*i+2], pair, counts))
    return out


if __name__ == "__main__":
    counts = Counter()
    bits, stars = producer.selected_atoms()
    inputs = (
        ("sampled", lambda: producer.sampled(2), (360, 360), (311, 311)),
        ("unpaired", lambda: producer.selected(bits, stars, (7, 5), False), (294, 42), (210, 42)),
    )
    for family, make, pinned, optimal in inputs:
        for n, clauses, digest, observed, best, winner, flips in observe(make, counts):
            assert (pinned, optimal) == (observed, best)
            if family == "sampled":
                assert 16*max(best) < 45*n < 16*min(pinned)
            else:
                assert winner == 1 and 16*best[1] < 45*n < 16*best[0]
            print(family, n, clauses, digest, pinned, optimal, winner, flips)
    print(dict(counts))
