"""Check the exact divisor filter against the difference space and all signed block quotients."""

from collections import Counter
from itertools import combinations, product
from math import gcd

from hidden_even_exterior_marks_on_expanding_pivots import star_matrix
from numbering_and_sibling_pairs_on_both_native_sat_printers import (
    full_block_quotients, private_support_divisor, record_source,
)
from repeated_star_parities_in_the_signed_socket_lift import (
    copy_differences, independent_cloud_signatures, recover,
)


def folded_source(order, private, twist):
    shared = 60 - private
    supports = [tuple(range(1, shared+1)) + tuple(range(shared+1+j*private, shared+1+(j+1)*private))
                for j in range(max(order)+1)]
    largest = max(max(s) for s in supports)
    rows = []
    for i, j in enumerate(order):
        pivot = largest+1+i
        sites = supports[j]
        for p, (a, b) in enumerate(zip(sites[::2], sites[1::2], strict=True)):
            rows.append((pivot if p < 15 else -pivot, -a if twist and i%2 else a, b))
    return record_source(rows)


def full_comparison(source):
    ids = tuple(star.pivot for star in source.stars)
    candidates = sorted((d for d in range(1, len(ids)+1) if len(ids)%d == 0), reverse=True)
    accepted = []
    grouped = {name: source.rows[30*i:30*(i+1)] for i, name in enumerate(ids)}
    names, masks = star_matrix(grouped)
    for d in candidates:
        blocks = [ids[i:i+d] for i in range(0, len(ids), d)]
        try:
            dense = independent_cloud_signatures(len(names), copy_differences(masks, blocks))
            chart = recover(source.rows, blocks, designated_pivots=ids)
        except ValueError:
            continue
        labels = {}
        for name, mask in zip(names, dense, strict=True):
            assert chart.coordinates[name][0] == labels.setdefault(mask, len(labels)+1)
        accepted.append((d, chart))
    assert list(full_block_quotients(source, candidates)) == accepted
    return {d: chart for d, chart in accepted}


def span_controls():
    # Distinct supports with two exclusive names can overlap arbitrarily on the shared coordinates.
    total = 0
    for patterns in product(range(8), repeat=3):
        supports = [mask | (3 << (3+2*i)) for i, mask in enumerate(patterns)]
        differences = [a ^ b for a, b in combinations(supports, 2)]
        for chosen in range(1, 1 << len(differences)):
            word = 0
            for i, diff in enumerate(differences):
                if chosen >> i & 1:
                    word ^= diff
            assert not word or word.bit_count() >= 4
            total += 1
    return total


if __name__ == "__main__":
    print("exact mask combinations:", span_controls(), flush=True)
    prices = Counter()
    for order in ((0, 1), (0, 0, 1, 1), (0, 0, 0, 1, 1, 1), (0, 1, 0, 2, 2, 0),
                  (0, 0, 1, 1, 0, 0, 2, 2)):
        boundaries = [i for i in range(1, len(order)) if order[i] != order[i-1]] + [len(order)]
        for private, twist in product((1, 2, 3, 60), (False, True)):
            source = folded_source(order, private, twist)
            assert private_support_divisor(source) == (None if private == 1 else gcd(*boundaries))
            accepted = full_comparison(source)
            prices[len(accepted)] += 1
            if order == (0, 1) and private == 1 and not twist:
                assert accepted[2].coordinates[60] == accepted[2].coordinates[61]
    print("signed divisor lists by number of actual accepted quotients:", dict(prices), flush=True)
