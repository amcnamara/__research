"""Independent common-suffix check on noncommuting single-qubit channels.

Exact probabilities use a tetrahedral Bloch frame. Tomography of the same
suffix on the four ordinary lab probes is a separate floating computation.
"""

import hashlib
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import sqrt


VERTICES = ((1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1))
ALL = tuple(range(8))
NAMES = ((3, 17, 22), (1, 13, 25), (5, 14, 27), (6, 20, 30))


def rotate(v, row):
    x, y, z = v
    if row & 1:
        x, y, z = y, z, x
    if row & 2:
        y, z = -y, -z
    return (x, y, z)


def inverse_rotate(v, row):
    x, y, z = v
    if row & 2:
        y, z = -y, -z
    if row & 1:
        x, y, z = z, x, y
    return (x, y, z)


def attenuation(row):
    return F(31, 32) if row & 4 else F(1)


def strength(row):
    return F(7, 8) if row & 4 else F(3, 4)


@cache
def probability(rows):
    first, rot1, rot2, last = rows
    vertex = rotate(rotate(VERTICES[first & 3], rot1), rot2)
    noise = attenuation(first) * attenuation(rot1) * attenuation(rot2)
    dot = sum(a * b for a, b in zip(vertex, VERTICES[last & 3]))
    return strength(last) * (1 + noise * dot / 3) / 2


@cache
def decision(rows):
    p = probability(rows)
    if 3 * p <= 1:
        return 0
    if 3 * p >= 2:
        return 1
    raise ValueError("a reachable tetrahedral input fell inside the gap")


@cache
def effect(suffix):
    *rotors, last = suffix
    a = strength(last) / 2
    b = tuple(a * x for x in VERTICES[last & 3])
    for row in reversed(rotors):
        b = tuple(attenuation(row) * c for c in inverse_rotate(b, row))
    return (a, *b)


def within(left, right, radius):
    # E = a I + (b_x X + b_y Y + b_z Z)/sqrt(3).
    diff = [x - y for x, y in zip(left, right)]
    remainder = radius - abs(diff[0])
    return remainder >= 0 and sum(x*x for x in diff[1:]) <= 3 * remainder**2


unreachable_middle = []
@cache
def estimate(suffix):
    # Run this entire actual suffix on |0>, |1>, |+>, and |+i>, then
    # perturb all four recorded probabilities before reconstructing E.
    measured = []
    seed = hashlib.sha256(bytes(suffix)).digest()
    for j, probe in enumerate(((0, 0, 1), (0, 0, -1), (1, 0, 0), (0, 1, 0))):
        v = probe
        for row in suffix[:-1]:
            v = tuple(float(attenuation(row)) * c for c in rotate(v, row))
        last = suffix[-1]
        p = float(strength(last)) * (1 + sum(x*y for x, y in zip(v, VERTICES[last & 3]))
                                     / sqrt(3)) / 2
        if 1/3 < p < 2/3:
            unreachable_middle.append((suffix, j, p))
        delta = (1 if seed[j] & 1 else -1) / 2048
        measured.append(p + delta)
    a = (measured[0] + measured[1]) / 2
    b = [(measured[2] - a) * sqrt(3), (measured[3] - a) * sqrt(3),
         (measured[0] - measured[1]) * sqrt(3) / 2]
    result = tuple(F(round(value * 65536), 65536) for value in (a, *b))
    assert within(effect(suffix), result, F(1, 48))
    return result


def suffix_lists(pools):
    tails = {4: [()]}
    numerical_merges = merges = 0
    for cut in (3, 2, 1):
        kept = []
        for row in pools[cut]:
            for tail in tails[cut + 1]:
                candidate = (row, *tail)
                for old in kept:
                    if within(estimate(candidate), estimate(old), F(1, 6)):
                        merges += 1
                        numerical_merges += int(effect(candidate) != effect(old))
                        assert within(effect(candidate), effect(old), F(5, 24))
                        break
                else:
                    assert all(not within(effect(candidate), effect(old), F(1, 8))
                               for old in kept)
                    kept.append(candidate)
        tails[cut] = kept
    return tails, merges, numerical_merges


def names_for(stage, width):
    if width == 5:
        return NAMES[stage]
    return tuple((name << (width - 5)) + (1 << (width - 5)) - 1 - i
                 for i, name in enumerate(NAMES[stage]))


def named_cells(prefix, suffixes, width=5):
    stage = len(prefix)
    signatures = [[decision((*prefix, u, *suffix)) for suffix in suffixes]
                  for u in ALL]
    names = names_for(stage, width)
    visited = []

    def group(lo, hi):
        active = sum(1 << i for i, name in enumerate(names) if lo <= name < hi)
        # One ordered suffix list is shared by both rows in each comparison.
        return any(signatures[u] != signatures[u & ~active] for u in ALL)

    def visit(lo, hi):
        visited.append((lo, hi))
        if not group(lo, hi):
            return []
        if hi == lo + 1:
            return [lo]
        mid = (lo + hi) // 2
        return visit(lo, mid) + visit(mid, hi)

    return tuple(visit(0, 1 << width)), len(visited)


def read_sparse(learner, read_bit, width=5):
    sparse = ()
    trace = []
    for stage in range(4):
        row = 0
        for name in learner(sparse):
            index = names_for(stage, width).index(name)
            trace.append((stage, name))
            row |= read_bit(stage, name) << index
        sparse += (row,)
    return sparse, tuple(trace)


def audit_tetrahedron():
    full = {cut: list(product(ALL, repeat=4-cut)) for cut in range(1, 5)}
    # All eight masks at each small bank. The proof only needs them to hit
    # one fixed witness pair at each successive fresh bank.
    tails, merges, distinct = suffix_lists([ALL] * 4)
    learned = {}
    tested_prefixes = 0
    for stage in range(4):
        for prefix in product(ALL, repeat=stage):
            predicted = named_cells(prefix, tails[stage + 1])
            assert predicted == named_cells(prefix, full[stage + 1])
            learned[prefix] = predicted[0]
            tested_prefixes += 1
    assert learned[()] == NAMES[0][:2]
    assert not any(decision((0, *f)) != decision((4, *f)) for f in full[1])
    assert {decision((0, *f)) for f in full[1]} == {0, 1}
    assert {decision((4, *f)) for f in full[1]} == {0, 1}

    words = 0
    real_reads = 0
    probability_changes = 0
    traces = set()
    for rows in product(ALL, repeat=4):
        sparse, trace = read_sparse(learned.__getitem__,
                                    lambda stage, name: rows[stage] >> NAMES[stage].index(name) & 1)
        for stage in range(4):
            # Check the stronger prefix invariant on every *common* suffix.
            assert all(decision((*sparse[:stage+1], *f)) == decision((*rows[:stage+1], *f))
                       for f in full[stage + 1])
        assert decision(sparse) == decision(rows)
        probability_changes += int(probability(sparse) != probability(rows))
        traces.add(tuple(trace))
        real_reads += len(trace)
        words += 1
    assert distinct and unreachable_middle and probability_changes and len(traces) > 1
    print("tetrahedral quantum memory", words, "tables", tested_prefixes, "prefixes",
          real_reads, "real reads", len(traces), "traces", probability_changes,
          "different sparse probabilities")
    print("backward representatives", [len(tails[k]) for k in (1, 2, 3)],
          "merges", merges, "unequal matrices", distinct,
          "intermediate numerical probes", len(unreachable_middle))
    selected = (3, 1, 2, 0)
    prefix_calls = []
    def wide_learner(p):
        found, calls = named_cells(p, tails[len(p)+1], 96)
        assert calls <= 1 + 2 * 96 * len(found)
        prefix_calls.append(calls)
        return found
    sparse, trace = read_sparse(wide_learner,
                                lambda stage, name: selected[stage] >> names_for(stage, 96).index(name) & 1,
                                96)
    assert decision(sparse) == decision(selected) and max(i.bit_length() for _, i in trace) == 96
    print("96-bit addresses", len(trace), "ordinary reads;", sum(prefix_calls), "prefix predicates")


def exact_pool_tests():
    # Enumerate every degree-at-most-one Boolean function on three sites and
    # both orientations of every pair. The four even words are pairwise
    # independent. Separate tables would create witnesses for identical tests.
    tables = [tuple([constant] * 8) for constant in (0, 1)]
    for i in range(3):
        for flip in (0, 1):
            tables.append(tuple((v >> i & 1) ^ flip for v in ALL))
    even = [v for v in ALL if v.bit_count() % 2 == 0]
    checks = 0
    best = F(1)
    for left, right in product(tables, repeat=2):
        for a, b in product((0, 1), repeat=2):
            event = tuple(x == a and y == b for x, y in zip(left, right))
            mean = F(sum(event), 8)
            assert F(sum(event[v] for v in even), 4) == mean
            if mean:
                best = min(best, mean)
            checks += 1
    assert best == F(1, 4)
    # Preserve the same oriented pair through successive independent pools.
    # Only the common row choices spelling this fixed target keep the pair
    # distinguishable; each sampled two-bit mask has hit probability 1/4.
    wanted = (1, 2, 0)
    one_pool = list(product(range(4), repeat=2))
    def future_answer(witness, future):
        # A four-state channel retains the witness bit and one live flag.
        live = all((v >> witness) & 1 == (t >> witness) & 1
                   for v, t in zip(future, wanted))
        return int(live if witness == 0 else not live)

    total = valid = 0
    for pools in product(one_pool, repeat=3):
        exhaustive = any((future_answer(0, f), future_answer(1, f)) == (1, 0)
                         for f in product(*pools))
        sequential = all(target in pool for target, pool in zip(wanted, pools))
        assert exhaustive == sequential
        valid += int(exhaustive)
        total += 1
    assert F(valid, total) == F(7, 16) ** 3
    print("one-row oriented tests", checks, "sharp hit", best, "three pools", valid, total)


def reestimate_and_packing():
    # A bias from a synthetic tomography probe can lie in the middle. An
    # actual gapped suffix is always measured anew. Inserting a permitted
    # fresh error into a numerically propagated effect would accumulate.
    actual = F(1, 4)
    estimate_propagated = actual + 48 * F(1, 96)
    assert estimate_propagated == F(3, 4) and actual + F(1, 96) < F(1, 3)
    for dimension in range(1, 6):
        h = dimension ** 2
        assert (F(1, 2) + F(1, 6)) ** h / F(1, 6) ** h == 4 ** h
        assert (F(1, 2) + F(1, 16)) ** h / F(1, 16) ** h == 9 ** h
    axes = [tuple(sign if j == i else 0 for j in range(3))
            for i in range(3) for sign in (-1, 1)]
    # Preparation and measurement of the six signed Pauli axes on one
    # qubit. An accept coin of probability 2/3 gives a legal gapped equality.
    for state, tested in product(axes, repeat=2):
        acceptance = F(1 + sum(x*y for x, y in zip(state, tested)), 3)
        assert (acceptance >= F(2, 3)) == (state == tested)
        assert state == tested or acceptance <= F(1, 3)
    print("fresh and repeatedly rounded effects", actual, estimate_propagated,
          "centered packing bases 4 and 9; six single-qubit equality tests")


if __name__ == "__main__":
    exact_pool_tests()
    audit_tetrahedron()
    reestimate_and_packing()
