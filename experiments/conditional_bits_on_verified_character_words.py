"""Check the neighbor-clearing map and conditional bits under the strict verified law."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
from math import comb

from check_residual_character_expanders import graph_rows
from check_affine_xor_path_evidence import direct_loss
from check_residual_loss_after_xor_extraction import assignment
from residual_loss_after_xor_extraction import extract_packets
from sampler_local_views import mgg_edges


def neighbor_map():
    checked = maximum = 0
    for degree in range(1, 9):
        preimages = Counter()
        for values in product(range(4), repeat=degree):
            # Bit zero is a, bit one is b. The unmodified cells live outside the star.
            infected = tuple(j for j, old in enumerate(values) if old & 1)
            if not infected:
                continue
            first = infected[0]
            new = tuple(0 if j == first else old & 2 if j in infected else old
                        for j, old in enumerate(values))
            assert not any(x & 1 for x in new)
            assert sum(x != 0 for x in new)+1 <= sum(x != 0 for x in values)
            preimages[new] += 1
            checked += 1
        assert max(preimages.values()) <= 2*((1 << degree)-1)
        maximum = max(maximum, max(preimages.values()))
    return checked, maximum


def head_counts(n, edges):
    m = 7*n+2*len(edges)
    maximum = (m-1)//16
    counts = {}
    for word in range(1 << n):
        heads = word.bit_count()
        conflicts = sum((word >> i & 1) and (word >> j & 1) for i, j in edges)
        spare = maximum-heads-conflicts
        if spare >= 0:
            counts[word] = (1 << heads)*sum(comb(n-heads, j) for j in range(min(spare, n-heads)+1))
    return counts


def pinned_checks():
    checked = 0
    observed = Fraction(1)
    for n, edges in ((4, list(combinations(range(4), 2))),
                     (9, [(i,(i+1) % 9) for i in range(9)]),
                     (16, sorted({tuple(sorted(e)) for e in mgg_edges(4)}))):
        counts = head_counts(n, edges)
        if n == 4:
            rows = graph_rows(n, edges, False)
            system = extract_packets(rows)
            dim, forms = system.coordinates()
            brute = Counter()
            for u in range(1 << dim):
                old = assignment(forms, u)
                if 16*direct_loss(rows, old) < len(rows):
                    brute[sum(old[3*i+1] << i for i in range(n))] += 1
            assert brute == counts
        neighbors = [set() for _ in range(n)]
        for i, j in edges:
            neighbors[i].add(j)
            neighbors[j].add(i)
        for root in range(n):
            other = [v for v in range(n) if v != root and v not in neighbors[root]]
            subset = []
            for v in other:
                if not (neighbors[v] & set(subset)):
                    subset.append(v)
                if len(subset) == 3:
                    break
            for length in range(len(subset)+1):
                mask = sum(1 << v for v in subset[:length])
                totals = defaultdict(lambda: [0, 0])
                for w, c in counts.items():
                    totals[w & mask][w >> root & 1] += c
                for pair in totals.values():
                    chance = Fraction(pair[1], sum(pair))
                    assert Fraction(1, 548) <= chance <= Fraction(1, 2)
                    observed = min(observed, chance)
                    checked += 1
    return checked, observed


if __name__ == "__main__":
    inputs, biggest = neighbor_map()
    posteriors, smallest = pinned_checks()
    print(f"{inputs:,} neighbor configurations, maximum local preimage count {biggest}")
    print(f"{posteriors} conditional probabilities from exact passing counts, minimum {smallest}")
