"""Literal failed-clause repair on the second centers of the augmented endpoint ring."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
from random import Random, SystemRandom

from anchored_independent_center_trap import zero_gauge
from passive_augmented_window_sample import AugmentedWindowRing
from sampling_a_random_clause_forest import cycle_image
from two_block_raw_spin_search import clone, loss


def compact(rows):
    names = sorted({abs(v) for row in rows for v in row})
    if not names or 0 in names or any(len(row) != 3 or len(set(map(abs, row))) != 3
                                      for row in rows):
        raise ValueError("expected nonempty proper ternary clauses")
    labels = {v: j for j, v in enumerate(names, 1)}
    return [tuple(labels[abs(v)] if v > 0 else -labels[-v] for v in row) for row in rows]


def failed(row, word):
    return all(word[abs(v)-1] != (v > 0) for v in row)


def walk(rows, word, threshold, cap, rng=None):
    """Return the first word with loss strictly below threshold, or the last word at cap."""
    if cap < 0 or threshold <= 0:
        raise ValueError("expected a nonnegative cap and positive threshold")
    rng = SystemRandom() if rng is None else rng
    word = list(word)
    touches = defaultdict(list)
    bad = []
    position = {}
    for j, row in enumerate(rows):
        for v in row:
            touches[abs(v)-1].append(j)
        if failed(row, word):
            position[j] = len(bad)
            bad.append(j)
    for step in range(cap+1):
        if len(bad) < threshold or step == cap:
            return tuple(word), len(bad), step
        site = abs(rng.choice(rows[rng.choice(bad)]))-1
        word[site] ^= 1
        for j in touches[site]:
            if failed(rows[j], word):
                if j not in position:
                    position[j] = len(bad)
                    bad.append(j)
            elif j in position:
                pos = position.pop(j)
                last = bad.pop()
                if pos < len(bad):
                    bad[pos] = last
                    position[last] = pos


def second_centers(raw, rows):
    """Extract the old word in the sorted compact order used by from_frontend."""
    sites = len({abs(v) for row in rows for v in row})
    width = sites + sum(map(len, rows))
    if len(raw) < 2*width:
        raise ValueError("incomplete doubled raw word")
    return raw[width:width+sites]


def passive_repair(rows, gamma, repeat, coupling, spacer, cap, rng=None):
    """Draw a fresh exact passive word on the registered layout and repair its old copy."""
    rng = SystemRandom() if rng is None else rng
    rows = compact(rows)
    ring = AugmentedWindowRing.from_frontend(rows, repeat, coupling, spacer)
    raw, _, _, _ = ring.sample_passive(rng)
    threshold = len(rows)*min(F(gamma), F(1, 32))
    return walk(rows, second_centers(raw, rows), threshold, cap, rng)


def projected_controls():
    # Enumerate the actual three outgoing flips at every failed printed row.
    count = 0
    examples = [[(1,), (-1, 2)], [(1, 2), (-2, 3)], [(1, 2, 3), (-2, -3, 1)]]
    for base in examples:
        work, consistency, fibers = clone(base)
        q = sum(map(len, base))
        rows, variables = [], q
        for clause in work+consistency:
            pads = tuple(range(variables+1, variables+4-len(clause)))
            variables += len(pads)
            rows.extend(clause+tuple(s*v for s, v in zip(signs, pads))
                        for signs in product((-1, 1), repeat=len(pads)))
        for source in product(range(2), repeat=max(fibers)):
            spin = [0]*variables
            for v, ports in fibers.items():
                for p in ports:
                    spin[p-1] = 2*source[v-1]-1
            if any(sum(spin[abs(v)-1]*(1 if v > 0 else -1) for v in row) < 0
                   for row in rows):
                continue
            for word in product(range(2), repeat=variables):
                d = sum(word[i] != (spin[i] > 0) for i in range(q))
                for row in rows:
                    if not failed(row, word):
                        continue
                    sites = [abs(v)-1 for v in row]
                    ds = [0 if i >= q else (1 if word[i] == (spin[i] > 0) else -1)
                          for i in sites]
                    change = sum((d+x)*(2*q-d-x)-d*(2*q-d) for x in ds)
                    assert change <= -sum(i < q for i in sites)
                    count += 1
    return count


def minority_controls():
    checked = 0
    base = [(1, 2, 3), (-1, 3, 4), (2, 4, -5), (2, 5, 6), (4, 5, 6)]
    for signs in product((-1, 1), repeat=6):
        rows = [tuple(v*signs[abs(v)-1] for v in row) for row in base]
        usage = Counter(v for row in rows for v in row)
        ref = tuple(usage[i] >= usage[-i] for i in range(1, 7))
        budget = sum(min(usage[i], usage[-i]) for i in range(1, 7))
        assert 3*loss(ref, rows) <= budget
        for word in product(range(2), repeat=6):
            bad = [r for r in rows if failed(r, word)]
            if bad and 3*len(bad) >= 2*budget:
                away = sum(word[abs(v)-1] == ref[abs(v)-1] for r in bad for v in r)
                assert 2*away <= 3*len(bad)
                checked += 1
    return checked


def main():
    projected, minority = projected_controls(), minority_controls()
    rng = Random(76195)
    outcomes = []
    for decorated in (False, True):
        rows, _, _, fibers = cycle_image(24, degree_eight=decorated)
        _, signed, _, _ = zero_gauge(rows)
        n = max(abs(v) for row in signed for v in row)
        width = n+3*len(signed)
        assert second_centers(tuple(range(2*width)), signed) == tuple(range(width, width+n))
        q = sum(map(len, fibers.values()))
        start = (0,)*n
        for threshold in (F(len(rows), 32), 1):
            end, missed, steps = walk(signed, start, threshold, 30*q*q, rng)
            assert loss(start, signed) >= F(len(rows), 8)
            assert loss(end, signed) == missed < threshold
            outcomes.append((len(rows), missed, steps))
    print(f"{projected} exact failed-row potential checks, {minority} minority-budget words")
    print("Seeded connected printed-cycle walks (rows, final loss, flips)", outcomes)


if __name__ == "__main__":
    main()
