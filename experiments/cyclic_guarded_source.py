"""Exact checks of the cyclic NAE compiler, signed pair aggregation and contractions."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import prod

from guarded_fiber_contraction import (
    BITS, TRIPLES, block_mass, guard_masses, guard_words, row_cost, split_clauses,
)


def rotate(word):
    return word[1:] + word[:1]


def complement(word):
    return tuple(1 - bit for bit in word)


def check_modules():
    square_words = guard_words()
    boundary_checks = 0
    min_guard = {}
    for six in product(BITS, repeat=6):
        for ref in BITS:
            min_guard[six, ref] = min(
                sum(min(row_cost(row, s, ref) for s in BITS) for row in split_clauses(six, h))
                for h in TRIPLES
            )
    for u, ref in product(TRIPLES, BITS):
        best = min(sum(min_guard[u + entry, ref] for entry in guards) for guards in square_words)
        assert best == int(u == (ref,) * 3)
    for num, denom in ((0, 1), (1, 7), (1, 2), (1, 1)):
        local = guard_masses(num, denom)
        h = {(u, ref): block_mass(local, u, [(ref,) * 4] * 24, square_words)
             for u, ref in product(TRIPLES, BITS)}
        transfer = {}
        if num:
            def face(u, subset, shift):
                return tuple((bit ^ ((shift >> i) & 1)) if subset >> i & 1 else 1
                             for i, bit in enumerate(u))
            for ref in BITS:
                def lookup(relative):
                    physical = complement(relative) if ref else relative
                    return h[physical, ref]
                values = {}
                for u in TRIPLES:
                    copied = [u]
                    for site in range(3):
                        copied.append(face(u, 1 << site, 0))
                        pair = 7 ^ (1 << site)
                        copied += [face(u, pair, shift) for shift in range(1, 8)
                                   if shift & pair == shift]
                    assert len(copied) == 13
                    assert all(any(truth) for truth in copied[1:])
                    values[u] = prod(map(lookup, copied))
                even = prod(lookup(u) for u in TRIPLES if sum(u) % 2 == 0)
                odd = prod(lookup(u) for u in TRIPLES if sum(u) % 2)
                assert all(weight == values[1, 1, 1] for u, weight in values.items() if any(u))
                assert values[0, 0, 0] * odd == values[1, 1, 1] * even
        for u in TRIPLES:
            v = complement(u)
            # Sum both reference sectors before multiplying modules.
            transfer[u] = sum(h[u, ref] * h[v, ref] for ref in BITS)
            assert h[u, 1] == h[v, 0]
            assert transfer[u] == 2 * h[u, 0] * h[v, 0]
            boundary_checks += 2
        weights = {u: transfer[u] * transfer[rotate(u)] * transfer[rotate(rotate(u))]
                   for u in TRIPLES}
        for u in TRIPLES:
            expected = weights[0, 0, 0] if len(set(u)) == 1 else weights[0, 0, 1]
            assert weights[u] == expected
            assert (weights[u] == 0) == (num == 0 and len(set(u)) == 1)
            if num == denom:
                assert len(set(weights.values())) == 1
    return boundary_checks


def aggregate(clauses):
    costs = Counter()
    for sites, signs in clauses:
        for i, j in combinations(range(3), 2):
            a, b = sorted((sites[i], sites[j]))
            costs[a, b, signs[i] ^ signs[j]] += 1
    base = 0
    edges = []
    for a, b in sorted({(a, b) for a, b, _ in costs}):
        c0, c1 = (costs[a, b, parity] for parity in BITS)
        base += min(c0, c1)
        if c0 != c1:
            edges.append((a, b, int(c1 > c0), abs(c0 - c1)))
    return base, edges


def cost(word, edges):
    return sum(weight for a, b, parity, weight in edges if word[a] ^ word[b] == parity)


def contract(edges, a, b, difference):
    result = []
    for u, v, parity, weight in edges:
        parity ^= difference * ((u == b) ^ (v == b))
        result.append((a if u == b else u, a if v == b else v, parity, weight))
    return result


def check_planar():
    words = list(product(BITS, repeat=4))
    scopes = list(combinations(range(4), 3))  # The entire graph embeds as K4.
    identities = contractions = deletions = 0
    for k in range(32):
        signs = [TRIPLES[(k * (2 * i + 1) + i * i) % 8] for i in range(4)]
        clauses = list(zip(scopes, signs)) + [(scopes[0], TRIPLES[(k // 8) + 2])]
        base, edges = aggregate(clauses)
        losses = []
        for word in words:
            failures = sum(len({word[site] ^ s for site, s in zip(sites, literals)}) == 1
                           for sites, literals in clauses)
            losses.append(failures)
            assert base + cost(word, edges) == len(clauses) + 2 * failures
            identities += 1
        # Fix differences in the star rooted at site zero, even where an edge has canceled.
        for length in range(1, 4):
            for differences in product(BITS, repeat=length):
                reduced = edges
                for b, difference in enumerate(differences, 1):
                    reduced = contract(reduced, 0, b, difference)
                constrained = [w for w in words if tuple(w[0] ^ w[b] for b in range(1, length + 1))
                               == differences]
                representatives = [w for w in words if not any(w[1:length + 1])]
                assert Counter(cost(w, edges) for w in constrained) == Counter(
                    cost(w, reduced) for w in representatives)
                contractions += 1
        for mask in range(1 << len(edges)):
            retained = [e for i, e in enumerate(edges) if not mask >> i & 1]
            removed_cost = sum(e[3] for i, e in enumerate(edges) if mask >> i & 1)
            values = [cost(w, retained) for w in words]
            worst_tie = max(loss for loss, v in zip(losses, values) if v == min(values))
            assert 2 * (worst_tie - min(losses)) <= removed_cost
            deletions += 1
    return identities, contractions, deletions


def check_nonfacial_moments():
    # A four-cycle and a diagonal; include opposite signs and a canceled edge.
    total = 0
    for extra in (Fraction(0), Fraction(-1, 2)):
        edges = [(0, 1, Fraction(1, 3)), (1, 2, Fraction(-2, 5)),
                 (2, 3, Fraction(1, 4)), (3, 0, Fraction(2, 3)), (0, 2, extra)]
        edges = [edge for edge in edges if edge[2]]
        by_boundary = Counter()
        for mask in range(1 << len(edges)):
            weight, odd = 1, 0
            for i, (a, b, coupling) in enumerate(edges):
                if mask >> i & 1:
                    weight *= coupling
                    odd ^= (1 << a) | (1 << b)
            by_boundary[odd] += weight
        for pins in range(8):
            limit = pins.bit_length()
            for marked in range(16):
                numerator = denominator = 0
                for word in range(16):
                    if any(((word >> i) ^ (word >> (i + 1)) ^ (pins >> i)) & 1
                           for i in range(limit)):
                        continue
                    weight = 1
                    for a, b, coupling in edges:
                        weight *= 1 + coupling * (-1) ** (((word >> a) ^ (word >> b)) & 1)
                    numerator += (-1) ** ((word & marked).bit_count() % 2) * weight
                    denominator += weight
                def restricted_moment(query):
                    value = 0
                    for subset in range(1 << limit):
                        marked_sites = query
                        for i in range(limit):
                            if subset >> i & 1:
                                marked_sites ^= 3 << i
                        value += (-1) ** ((subset & pins).bit_count() % 2) * by_boundary[marked_sites]
                    return value
                assert numerator * restricted_moment(0) == denominator * restricted_moment(marked)
                total += 1
        # Toggle a specific chain with arbitrary marked endpoints, then evaluate the even polynomial.
        for path in range(1 << (len(edges) - 1)):
            boundary = 0
            factor = 1
            modified = []
            for i, (a, b, coupling) in enumerate(edges):
                if path >> i & 1:
                    boundary ^= (1 << a) | (1 << b)
                    factor *= coupling
                    coupling = 1 / coupling
                modified.append((a, b, coupling))
            even = 0
            for subset in range(1 << len(edges)):
                odd, weight = 0, 1
                for i, (a, b, coupling) in enumerate(modified):
                    if subset >> i & 1:
                        odd ^= (1 << a) | (1 << b)
                        weight *= coupling
                if not odd:
                    even += weight
            assert factor * even == by_boundary[boundary]
    return total


if __name__ == "__main__":
    print("boundary sectors, pair energies, contractions, deletion sets, pinned parities:",
          check_modules(), *check_planar(), check_nonfacial_moments())
