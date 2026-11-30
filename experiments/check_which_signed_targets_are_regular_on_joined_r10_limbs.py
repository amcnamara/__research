"""Recover and classify actual odd targets of all two-limb signings, with finite minor certificates."""

from itertools import combinations, product
from random import Random

from check_connected_regular_horn_heads_with_r10_minors import R10, limb_requests
from excluded_normal_minors import dual_columns
from marked_cographic_syndromes_on_antipodal_horn_regions import signed_odd_price
from rounding_graphic_whole_star_comparisons_after_parity_pins import standard_columns
from signed_regular_circuits_for_antipodal_horn_words import labelled_tu_signing, marked_component, regular_support


def fano_witness(columns):
    _, rank = standard_columns(columns)
    for contracted in combinations(range(len(columns)), rank-3):
        rest = [j for j in range(len(columns)) if j not in contracted]
        standard, _ = standard_columns([columns[j] for j in (*contracted, *rest)])
        q = max(standard[:len(contracted)], default=0).bit_length()
        if q != rank-3:
            continue
        points = {s >> q: j for s,j in zip(standard[len(contracted):], rest)}
        if all(x in points for x in range(1, 8)):
            return contracted, [points[x] for x in range(1,8)]
    return None


def single_block():
    mark = R10[5]
    flat = {}
    irregular = 0
    for v in range(32):
        columns = R10+[v]
        expected = v == 0 or v in R10
        if not expected:
            assert fano_witness(columns) and fano_witness(dual_columns(columns))
            irregular += 1
        if v in R10:
            for functional in range(1,32):
                yes = lambda a: (functional & a).bit_count() % 2
                contracted = [a for a in R10 if not yes(a)]
                if yes(mark) and yes(v) and standard_columns(contracted)[1] == 4:
                    flat[v] = functional
                    break
            assert v in flat
    return irregular, len(flat)


def actual_column_check(targets):
    rows, carries, blocks = limb_requests(targets)
    price = signed_odd_price(rows, [1]*len(rows))
    ordered = sorted(price.weights.keys()-set(carries))
    assert all(price.weights[v] for v in ordered) and all(price.weights[h] == 0 for h in carries)
    std, _ = standard_columns([price.columns[v] for v in carries+ordered]+[price.syndrome])
    shift = max(std[:len(carries)]).bit_length()
    paid = [v >> shift for v in std[len(carries):]]
    expected = dict.fromkeys(ordered, 0)
    target = 0
    for i,(names, rhs) in enumerate(blocks):
        target |= rhs << (5*i)
        for j,v in enumerate(names):
            expected[v] |= R10[j] << (5*i)
    assert paid == standard_columns([expected[v] for v in ordered]+[target])[0]
    word = dict.fromkeys(ordered, 0)
    for names, rhs in blocks:
        word.update({names[j]: 1 for j in range(5) if rhs >> j & 1})
    for a,b,h in rows[::2]:
        word[h] = 1-(word[abs(a)] ^ (a < 0))-(word[abs(b)] ^ (b < 0))
        assert word[h] in (0, 1)
    assert all(sum(word[abs(v)] ^ (v < 0) for v in row) == 1 for row in rows)
    if target:
        labels, matrix = marked_component(paid)
        assert labels == list(range(len(paid)))
        regular = labelled_tu_signing(matrix) is not None
    else:
        _, matrix = marked_component(paid[:-1])
        assert labelled_tu_signing(matrix) is not None
        regular = True
    return regular


def two_blocks():
    accepted = 0
    for targets in product(range(32), repeat=2):
        expected = all(v in (0,R10[5]) for v in targets) or (
            targets.count(0) == 1 and max(targets) in R10)
        assert actual_column_check(targets) == expected, targets
        accepted += expected
    return accepted, 32**2-accepted


def minimum_weight_through_every_label():
    rng = Random(882251)
    solves = candidates = 0
    for mark in range(10):
        columns = [c for i,c in enumerate(R10) if i != mark]+[R10[mark]]
        feasible = []
        for pattern in range(1 << 9):
            support = [i for i in range(9) if pattern >> i & 1]
            value = 0
            for i in support:
                value ^= columns[i]
            if value == columns[-1]:
                feasible.append(support)
        for _ in range(12):
            weights = [rng.randint(1,31) for _ in range(9)]
            chosen = regular_support(columns, weights)
            assert sorted(chosen) in feasible
            assert sum(weights[i] for i in chosen) == min(sum(weights[i] for i in s) for s in feasible)
            solves += 1
            candidates += len(feasible)
    return solves, candidates


if __name__ == "__main__":
    print("Nonparallel extensions with two forbidden minors and verified rank-four flats", single_block())
    print("Exact minima through each labelled R10 element and its feasible supports", minimum_weight_through_every_label())
    print("All two-limb signed odd targets after the actual free carry contractions", two_blocks())
