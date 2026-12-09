"""Exact coverage of fixed masks on negative two-clique permissions."""

from collections import Counter
from functools import reduce
from itertools import combinations, permutations, product
from math import comb
from operator import or_

from fixed_permission_masks_on_numbered_matching_supergraphs import (
    mask_for_extras, permutation_edges, row_bit_deletions, triangular_missing,
)


def six_cycles():
    perms = tuple(permutation_edges(p) for p in permutations(range(3)))
    hosts = tuple(511 ^ p for p in perms)
    hits = {m: tuple(i for i, z in enumerate(hosts) if (m & z) in perms)
            for m in range(512)}
    histogram = Counter(map(len, hits.values()))
    assert histogram == {0: 428, 1: 72, 2: 12}
    covers = {v for v in hits.values() if v}
    assert all(len(set().union(*v)) < 6 for v in combinations(covers, 3))
    local_menu = (84, 98, 140, 161)
    assert set().union(*(set(hits[m]) for m in local_menu)) == set(range(6))
    pairs = {h for h in covers if len(h) == 2}
    clusters = {frozenset(v for edge in pairs if i in edge for v in edge)
                for i in range(6)}
    assert len(clusters) == 2 and all(len(part) == 3 for part in clusters)
    # For one parity vector, each maximal rectangle omits one symbol per side.
    indices = (
        ((0,), (1,)),
        ((0, 0), (1, 1), (2, 2)),
        ((0, 0, 0), (0, 1, 1), (1, 0, 1), (1, 1, 0), (2, 2, 2)),
    )
    old = 1
    whole = []
    for t, missing in enumerate(indices, 1):
        assert len(missing) == (3*old+1)//2
        for word in product(range(3), repeat=t):
            assert any(all(a != b for a, b in zip(word, deleted)) for deleted in missing)
        old = len(missing)
        whole.append(2**t * old)
    assert whole == [4, 12, 40]
    return histogram, whole


def triangular_controls():
    pairs = 0
    for n in range(2, 7):
        perms = tuple(permutations(range(n)))
        matchings = tuple(map(permutation_edges, perms))
        for i, pi in enumerate(perms):
            missing = triangular_missing(pi)
            assert missing.bit_count() == n*(n+1)//2
            for j, matching in enumerate(matchings):
                if i == j:
                    assert missing & matching == matching
                else:
                    assert missing & matching != matching
                    assert missing & matching & ~matchings[i]
                pairs += 1
    perms = tuple(permutations(range(3)))
    mats = set(map(permutation_edges, perms))
    triangle_hits = [sum((m & triangular_missing(p)) in mats for p in perms)
                     for m in range(512)]
    assert max(triangle_hits) == 1
    return pairs, Counter(triangle_hits)


def few_extras():
    priced = examples = 0
    for n in range(2, 5):
        pieces = row_bit_deletions(n)
        for pi in permutations(range(n)):
            matching = permutation_edges(pi)
            outside = [j for j in range(n*n) if not (matching >> j) & 1]
            for k in range(min(len(outside), 4)+1):
                for extras in combinations(outside, k):
                    missing = matching | sum(1 << j for j in extras)
                    keep, used = mask_for_extras(pi, missing, pieces)
                    assert keep & missing == matching and len(used) <= k
                    priced += 1
    for n in range(4, 15):
        for k in range(1, n//2+1):
            family = []
            for active in combinations(range(n-k), k):
                pi = list(range(n))
                for u, v in zip(active, range(n-k, n)):
                    pi[u], pi[v] = pi[v], pi[u]
                matching = permutation_edges(pi)
                extras = sum(1 << (j*n+j) for j in active)
                family.append((matching, extras))
                for j in active:
                    helper = pi[j]
                    # The helper's unique incident row cell forces column j.
                    assert (matching | extras) >> (helper*n) & ((1 << n)-1) == 1 << j
            assert len(family) == comb(n-k, k)
            for (m, e), (other, unused) in combinations(family, 2):
                assert other & e and m & unused
                examples += 1
    return priced, examples


def linked_blocks():
    # A directed forward bridge cannot be used by any permutation on the
    # whole host. Check connected, padded examples with independently
    # chosen links against literal placements on all rows.
    proved = 0
    for extra in (0, 1):
        n = 6+extra
        perms = tuple(map(permutation_edges, permutations(range(n))))
        local = tuple(permutation_edges(p) for p in permutations(range(3)))
        for x, y in product(local, repeat=2):
            allowed = [(i+s, j+s) for z, s in ((x, 0), (y, 3))
                       for i, j in product(range(3), repeat=2) if not z >> (3*i+j) & 1]
            bridges = [(2, 3)]
            if extra:
                allowed.append((6, 6))
                bridges.append((5, 6))
            missing = sum(1 << (n*i+j) for i, j in allowed+bridges)
            bridge_mask = sum(1 << (n*i+j) for i, j in bridges)
            good = [p for p in perms if p & missing == p]
            assert len(good) == 4 and all(p & bridge_mask == 0 for p in good)
            # The two local perfect matchings at each block use all twelve
            # cyclic cells; the union over true full permutations excludes the bridges.
            assert reduce(or_, good) == missing ^ bridge_mask
            proved += len(perms)
    return proved


if __name__ == "__main__":
    print("six-cycle hit counts and exact product menu sizes", six_cycles())
    print("triangular pairs and full 512-mask control", triangular_controls())
    print("bounded-extra isolations and incompatible subset pairs", few_extras())
    print("literal placements on connected cyclic packets and padded hosts", linked_blocks())
