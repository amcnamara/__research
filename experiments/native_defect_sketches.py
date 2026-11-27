"""Exact native syndrome counts, density branches and crossover postselection controls."""

from collections import Counter
from itertools import product
from random import Random

from dense_affine_conditioning import fails, full, parity
from grouped_tree_selection import insert


def restrict_flat(chart, event):
    """Independent original equations of the forbidden flat in this chart."""
    reduced = chart
    independent = []
    for mask, bit in event:
        child = reduced.pin(mask, bit)
        if child is None:
            return None
        if len(child.directions) < len(reduced.directions):
            independent.append((mask, bit))
        reduced = child
    return independent


def plane_packing(chart, events):
    span = {}
    packed = []
    for event in events:
        reduced = restrict_flat(chart, event)
        if reduced is None or len(reduced) != 2:
            continue
        trial = span.copy()
        for mask, _ in reduced:
            coeff = sum(parity(mask & v) << i for i, v in enumerate(chart.directions))
            insert(trial, coeff)
        if len(trial) == len(span) + 2:
            packed.append(reduced)
            span = trial
    return packed


def dense_count(chart, events, cap):
    """Return the count, or None when the number of packed planes exceeds the cap."""
    packed = plane_packing(chart, events)
    if len(packed) > cap:
        return None
    cells = [chart]
    for first, second in packed:
        next_cells = []
        for c in cells:
            for a, b in product(range(2), repeat=2):
                if (a, b) != (first[1], second[1]):
                    next_cells.append(c.pin(first[0], a).pin(second[0], b))
        cells = next_cells
    count = 0
    for c in cells:
        for event in events:
            eqs = restrict_flat(c, event)
            if eqs is None:
                continue
            assert len(eqs) <= 1
            if not eqs:
                c = None
                break
            mask, bit = eqs[0]
            c = c.pin(mask, 1 ^ bit)
        if c is not None:
            count += 1 << len(c.directions)
    return count


def histogram(chart, events):
    """Grow the budget until the output accounts for the whole parity slice."""
    cap = 0
    while True:
        prefixes = [(0, chart, [])]
        result = {}
        for i, event in enumerate(events):
            following = []
            for mask, c, excluded in prefixes:
                for bit in (0, 1):
                    child = c
                    tests = excluded
                    if bit:
                        for form, value in event:
                            child = child.pin(form, value)
                            if child is None:
                                break
                    else:
                        tests = excluded + [event]
                    if child is None:
                        continue
                    mass = dense_count(child, tests, cap)
                    if mass:
                        next_mask = mask | (bit << i)
                        following.append((next_mask, child, tests))
                        if i + 1 == len(events):
                            result[next_mask] = mass
            prefixes = following
        if not events:
            return {0: 1 << len(chart.directions)}
        if sum(result.values()) == 1 << len(chart.directions):
            return result
        cap += 1


def affine_histogram(chart, events):
    def signature(word):
        return sum(fails(word, e) << i for i, e in enumerate(events))

    origin = signature(chart.offset)
    basis = {}
    for v in chart.directions:
        insert(basis, signature(chart.offset ^ v) ^ origin)
    image = [origin]
    for v in basis.values():
        image += [y ^ v for y in image]
    size = 1 << (len(chart.directions) - len(basis))
    return Counter({y: size for y in image})


def rank_histogram(chart, events):
    """Split independent maximum-rank flat tests and sum the final affine images."""
    forms = [r for e in events if (r := restrict_flat(chart, e)) is not None]
    rank = max((len(r) for r in forms), default=0)
    if rank <= 1:
        return affine_histogram(chart, events)
    span = {}
    packed = []
    for row in forms:
        if len(row) != rank:
            continue
        trial = span.copy()
        for mask, _ in row:
            insert(trial, sum(parity(mask & v) << i for i, v in enumerate(chart.directions)))
        if len(trial) == len(span) + rank:
            span = trial
            packed.extend(mask for mask, _ in row)
    counts = Counter()
    for values in product(range(2), repeat=len(packed)):
        cell = chart
        for mask, bit in zip(packed, values):
            cell = cell.pin(mask, bit)
        counts.update(rank_histogram(cell, events))
    return counts


def higher_rank_controls():
    rng = Random(451234)
    atoms = points = 0
    for _ in range(120):
        n = rng.randrange(4, 9)
        chart = full(n)
        events = [tuple((rng.randrange(1, 1 << n), rng.randrange(2))
                        for _ in range(rng.randrange(1, 5))) for _ in range(7)]
        actual = rank_histogram(chart, events)
        direct = Counter(sum(fails(w, e) << i for i, e in enumerate(events))
                         for w in chart.points())
        assert actual == direct
        atoms += len(actual)
        points += sum(actual.values())
    return atoms, points


def random_native():
    rng = Random(23546355)
    trials = points = syndromes = 0
    for _ in range(180):
        n = rng.randrange(4, 10)
        rows = [rng.sample(range(n), 3) for _ in range(rng.randrange(1, 8))]
        mark = rng.randrange(n)
        value = rng.randrange(2)
        chart = full(n).pin(1 << mark, value)
        for row in rows:
            chart = chart.pin(sum(1 << v for v in row), 1)
            if chart is None:
                break
        if chart is None:
            continue
        events = [((1 << a, 1), (1 << b, 1)) for a, b, _ in rows]
        direct = Counter()
        for w in chart.points():
            mask = sum((sum((w >> i) & 1 for i in r) == 3) << j for j, r in enumerate(rows))
            assert mask == sum(fails(w, e) << j for j, e in enumerate(events))
            direct[mask] += 1
            points += 1
        actual = histogram(chart, events)
        assert actual == dict(direct) == rank_histogram(chart, events)
        degree_bound = 2 * (len(actual) - 1).bit_length()
        assert min(actual.values()) * (1 << degree_bound) >= 1 << len(chart.directions)
        trials += 1
        syndromes += len(actual)
    return trials, points, syndromes


def disk_controls():
    comparisons = trees = 0
    for a, b in product(range(2), repeat=2):
        c = 1 ^ a ^ b
        boundaries = [(a, b, c), (b, c, a), (a, c, b)]
        outcomes = []
        for states in product(range(2), repeat=3):
            bad = []
            for (x, y, z), flip in zip(boundaries, states):
                p = ((1 ^ x) & (1 ^ z)) ^ flip
                q = ((1 ^ x) & (1 ^ y)) ^ flip
                r = ((1 ^ y) & (1 ^ z)) ^ flip
                occupancy = [x+p+q, y+q+r, z+r+p]
                assert all(v % 2 for v in occupancy)
                bad.append(sum((v == 3) << i for i, v in enumerate(occupancy)))
            syndrome = sum(val << (3*i) for i, val in enumerate(bad))
            assert all(bool(val) == bool(t) for val, t in zip(bad, states))
            outcomes.append(syndrome)
            comparisons += 1
        assert len(set(outcomes)) == 8
        for i, j in product(range(8), repeat=2):
            assert outcomes[i] ^ outcomes[j] == outcomes[i ^ j]
        # Restrictions of physical syndrome tests comprise all functionals of
        # the three private switches, including every adaptive second query.
        for first, on_zero, on_one in product(range(8), repeat=3):
            accepted = [w for w in range(8) if parity(w & first) == 0 and parity(w & on_zero) == 0]
            assert len(accepted) >= 2 and 0 in accepted
            other = [w for w in range(8) if parity(w & first) and not parity(w & on_one)]
            assert 0 not in other
            trees += 1
    return comparisons, trees


def quadratic_minimum():
    n = 4
    terms = [i for i in range(1 << n) if i.bit_count() <= 2]
    sharp = 0
    for coeff in range(1, 1 << len(terms)):
        q = [u for j, u in enumerate(terms) if coeff >> j & 1]
        mass = sum(sum((w & u) == u for u in q) % 2 for w in range(1 << n))
        assert mass >= 4
        sharp += (mass == 4)
    return (1 << len(terms)) - 1, sharp


if __name__ == '__main__':
    print('Native pinned charts, parity words, attained syndrome cells:', random_native())
    print('Rank-four affine-pattern controls, syndrome atoms and words:', higher_rank_controls())
    print('Crossover words and adaptive two-query trees:', disk_controls())
    print('Quadratic minimum-weight checks, sharp cases:', quadratic_minimum())
