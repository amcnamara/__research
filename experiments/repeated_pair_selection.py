"""Exact equality, majority decoding, empirical modes, and trace-mask controls."""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb

from witness_pencils import gf_mul, rank


PAIRS = (3, 5, 6)  # Three site masks 12, 13, 23 in local bit order.


def corners(kind, f):
    return (f,) if kind == "OR" else (f, f ^ 7)


def raw_loss(x, forbidden):
    return int(x in forbidden)


def binary_loss(x, forbidden, choices):
    return sum(((x ^ f) & PAIRS[j]) == 0 for f, j in zip(forbidden, choices))


def gadget(kind):
    # (local site tuple, base forbidden pattern). OR uses !x OR y and its reverse,
    # with independent padding bits; NAE repeats (x,!y,z) with the two z signs.
    if kind == "OR":
        return [((0, 1, 2), 1), ((0, 1, 2), 5), ((0, 1, 3), 2), ((0, 1, 3), 6)]
    return [((0, 1, 2), 2), ((0, 1, 2), 6)]


def local_word(x, sites):
    return sum(((x >> site) & 1) << bit for bit, site in enumerate(sites))


def equality_controls():
    checked = 0
    for kind in ("OR", "NAE"):
        rows = gadget(kind)
        for physical in range(1 << (4 if kind == "OR" else 3)):
            unequal = (physical & 1) != ((physical >> 1) & 1)
            local = [(local_word(physical, sites), corners(kind, f)) for sites, f in rows]
            assert sum(raw_loss(x, forbidden) for x, forbidden in local) == unequal
            minimum = len(rows)
            # There are exactly four scored forbidden corners in either gadget.
            for labels in product(range(3), repeat=4):
                pos = total = 0
                for x, forbidden in local:
                    loss = binary_loss(x, forbidden, labels[pos:pos+len(forbidden)])
                    assert loss <= 1
                    pos += len(forbidden)
                    total += loss
                assert pos == 4 and total >= unequal
                minimum = min(minimum, total)
                checked += 1
            assert minimum == unequal
    return checked


def ring_controls():
    # Three copies on C3: every nonempty minority is one site with two boundary edges.
    # Each subset is a distinct source formula on the same triple of old sites.
    checks = formulas = 0
    copy_tuples = list(product(range(8), repeat=3))
    for kind in ("OR", "NAE"):
        patterns = tuple(range(8 if kind == "OR" else 4))
        gains = {}
        for f, old, repaired in product(patterns, range(8), range(8)):
            forbidden = corners(kind, f)
            gains[f, old, repaired] = max(
                binary_loss(repaired, forbidden, labels)-binary_loss(old, forbidden, labels)
                for labels in product(range(3), repeat=len(forbidden)))
        compiled = []
        for copies in copy_tuples:
            x, y, z = copies
            w = (x & y) | (x & z) | (y & z)
            cut = (x ^ y).bit_count()+(y ^ z).bit_count()+(z ^ x).bit_count()
            assert cut == 2*sum((v ^ w).bit_count() for v in copies)
            # Pair choices are unrelated across layers and corners. Maximizing
            # each row's gain covers their entire Cartesian product exactly.
            gain = [sum(gains[f, u, w] for u in copies) for f in patterns]
            before = [sum(raw_loss(u, corners(kind, f)) for u in copies) for f in patterns]
            after = [3*raw_loss(w, corners(kind, f)) for f in patterns]
            compiled.append((cut, gain, before, after))
        for mask in range(1, 1 << len(patterns)):
            selected = [f for f in patterns if mask >> f & 1]
            delta = len(selected)
            repetitions = (delta+1)//2
            assert 2*repetitions >= delta
            old_minimum = min(sum(raw_loss(u, corners(kind, f)) for f in selected) for u in range(8))
            raw_minimum = 3*delta+1
            for cut, gains_by_row, old, new in compiled:
                equality = repetitions*cut
                assert sum(gains_by_row[f] for f in selected) <= equality
                initial = sum(old[f] for f in selected)+equality
                assert sum(new[f] for f in selected) <= initial
                raw_minimum = min(raw_minimum, initial)
                checks += 1
            assert raw_minimum == 3*old_minimum
            formulas += 1
    return formulas, checks


def selected_ring_minimum(primary, chosen):
    """Exact optimum with fixed physical equality labels and free private bits."""
    K = len(primary)
    # C_K has h=2/floor(K/2); four old OR clauses use each site.
    repetitions = 2*(K//2)
    edge_by_site = []
    for bit in range(3):
        target_endpoints = 3*((chosen >> bit) & 1)
        fixed = []
        for sites, f in gadget("OR"):
            x = local_word(target_endpoints, sites)
            fixed.append(next(j for j in range(3) if binary_loss(x, (f,), (j,)) == 0))
        penalties = [
            min(sum(binary_loss(local_word(ab | (private << 2), sites), (f,), (j,))
                    for (sites, f), j in zip(gadget("OR"), fixed)) for private in range(4))
            for ab in range(4)]
        edge_by_site.append(penalties)
    edge = [[repetitions*sum(p[((a >> i) & 1)+2*((b >> i) & 1)]
                             for i, p in enumerate(edge_by_site)) for b in range(8)] for a in range(8)]
    best = None
    for start in range(8):
        costs = {start: primary[0][start]}
        for row in primary[1:]:
            costs = {b: row[b]+min(cost+edge[a][b] for a, cost in costs.items()) for b in range(8)}
        circular = min(cost+edge[a][start] for a, cost in costs.items())
        best = circular if best is None else min(best, circular)
    return best


def adaptive_witness_controls():
    # Raw primary formula = even parity, printed as four proper ORs. Using pair
    # 12 at every corner blocks every word, with minimum loss one. Change just
    # the corner w^4 to pair 13 and exactly the specified even word w survives.
    fs = (1, 2, 4, 7)
    targets = (0, 3, 5, 6)
    endpoint_modes = (0,)*4
    minimum = min(sum(binary_loss(x, (f,), (j,)) for f, j in zip(fs, endpoint_modes))
                  for x in range(8))
    assert minimum == 1
    cases = 0
    for K, residual_count, extra_failures in product((4, 9), (0, 1), (0, 3)):
        # Outcomes share a target across all corners; order inside each fiber varies.
        # The failing atom has all modes on every layer. Each successful atom has
        # a different physical witness. The full formula includes equality gadgets.
        outcomes = list(targets)+[None]*extra_failures
        u = Q(1, 4)
        successful, exception_sum, mode_counts = 0, 0, Counter()
        current_witnesses = []
        for target in outcomes:
            choices = [[int(target is not None and f == (target ^ 4) and
                            (i+f) % K >= residual_count) for i in range(K)] for f in fs]
            for j, selected_fiber in enumerate(choices):
                mode_counts[j, 0] += selected_fiber.count(0)
                mode_counts[j, 1] += selected_fiber.count(1)
            depleted = sum(row.count(0) < u*K for row in choices)
            exception_sum += depleted
            primary = [[sum(binary_loss(x, (f,), (fiber[i],)) for f, fiber in zip(fs, choices))
                        for x in range(8)] for i in range(K)]
            loss = [sum(layer[x] for layer in primary) for x in range(8)]
            candidates = {x for x, value in enumerate(loss) if value <= residual_count}
            # Verify the actual minimum also allowing unequal copies and every
            # assignment of the equality gadgets' private sites.
            chosen = 0 if target is None else target
            assert selected_ring_minimum(primary, chosen) == min(loss)
            if target is None:
                assert not candidates
            else:
                assert candidates == {target}
                modal_word_loss = sum(binary_loss(target, (f,), (0,)) for f in fs)
                assert modal_word_loss <= Q(loss[target], 1)/(u*K)+depleted
                successful += 1
                current_witnesses.append(target)
        assert set(current_witnesses) == set(targets)
        assert all(mode_counts[j, 0] > mode_counts[j, 1] for j in range(4))
        p = Q(successful, len(outcomes))
        empirical_bound = Q(residual_count, 1)/(u*K)+Q(exception_sum, len(outcomes))/p
        assert minimum <= empirical_bound
        if residual_count == 0:
            assert minimum == empirical_bound
        cases += 1
    return cases


def trace_controls():
    modulus_by_degree = {3: 0b1011, 4: 0b10011, 5: 0b100101, 6: 0b1000011}
    rank_checks = enumerations = pin_checks = 0
    rates = []
    for K, t in ((4, 1), (4, 2), (9, 1), (9, 2), (9, 3), (16, 2), (25, 2), (36, 2)):
        bits = K.bit_length()
        q = 1 << bits
        modulus = modulus_by_degree[bits]

        def trace(x):
            total = 0
            for _ in range(bits):
                total ^= x
                x = gf_mul(x, x, modulus)
            assert total in (0, 1)
            return total

        generators = [0]*(bits*t)
        for i, label in enumerate(range(1, K+1)):
            sq = gf_mul(label, label, modulus)
            power = label
            for j in range(t):
                for b in range(bits):
                    if trace(gf_mul(1 << b, power, modulus)):
                        generators[j*bits+b] |= 1 << i
                power = gf_mul(power, sq, modulus)
        columns = [sum(((row >> j) & 1) << i for i, row in enumerate(generators)) for j in range(K)]
        for d in range(1, min(2*t, K)+1):
            for pick in combinations(columns, d):
                assert rank(pick) == d
                rank_checks += 1
        # Enumerate all coefficients via the linear binary basis above, including
        # repeats if this shortened finite code has a kernel.
        masks = [0]
        for generator in generators:
            masks.extend([x ^ generator for x in masks])
        assert len(masks) == q**t
        enumerations += len(masks)
        support = Counter(masks)
        prob = Q(support[0], len(masks))
        assert prob == Q(1, 1 << rank(columns))
        # Exact finite versions of the matching polynomial scales. For the upper
        # bound average the square of the sum of all weight <=t Walsh characters.
        assert Q(1, q**t) <= prob <= Q(1, sum(comb(K, d) for d in range(min(t, K)+1)))
        rates.append((K, t, str(prob)))
        # For each possible mask bit at a copy, test all seven pinned corners
        # directly. The forbidden row 100 makes bit 1 select the incompatible 12.
        possible = []
        for bit in range(2):
            good = []
            for w in range(8):
                labels = [bit ^ int(f == 4) for f in range(1, 8)]
                if all(binary_loss(w, (f,), (j,)) == 0 for f, j in zip(range(1, 8), labels)):
                    good.append(w)
            possible.append(good)
        assert possible == [[0], []]
        assert all(any(binary_loss(w, (f,), (0,)) for f in range(1, 8)) for w in range(8))
        physical_successes = sum(count for mask, count in support.items()
                                 if all(possible[(mask >> i) & 1] for i in range(K)))
        assert Q(physical_successes, len(masks)) == prob
        if K >= 25 and t <= 2:
            assert prob == Q(1, q**t)
        pin_checks += len(support)
    return rank_checks, enumerations, pin_checks, rates


if __name__ == "__main__":
    formulas, majority = ring_controls()
    ranks, coefficients, pins, rates = trace_controls()
    print(f"Verified {equality_controls()} complete equality-gadget choices, {formulas} source formulas, "
          f"and {majority} exhaustive three-layer repairs with exact raw optima.")
    print(f"Verified {adaptive_witness_controls()} correlated modal laws with different successful "
          "witnesses and tight zero-loss bounds.")
    print(f"Verified {ranks} joint fair-bit projections, {coefficients} coefficient tuples, "
          f"and {pins} distinct pinned output masks. Exact rates {rates}.")
