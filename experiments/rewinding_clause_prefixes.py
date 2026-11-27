"""Exact survival on two orders of native ternaries with degenerate zero spaces."""

from collections import defaultdict
from fractions import Fraction
from itertools import combinations


def guard(guard_bit, data_bits):
    a, b, c, d, e = data_bits
    arrows = [(a, b, 1, 0), (b, c, 1, 0), (c, a, 1, 1),
              (a, d, 0, 0), (d, e, 1, 0), (e, a, 1, 0)]
    return [((guard_bit, i, j), (1, p, q)) for i, j, p, q in arrows]


def passes(word, clause):
    sites, forbidden = clause
    return any((word >> i & 1) != b for i, b in zip(sites, forbidden))


def components(words, move_masks):
    unseen = set(words)
    groups = []
    while unseen:
        start = unseen.pop()
        group = {start}
        frontier = [start]
        while frontier:
            current = frontier.pop()
            for mask in move_masks:
                other = current ^ mask
                if other in unseen:
                    unseen.remove(other)
                    group.add(other)
                    frontier.append(other)
        groups.append(frozenset(group))
    return groups


def trace_order(n, events, moves):
    words = frozenset(range(1 << n))
    masses = {words: Fraction(1)}
    smallest_global = smallest_component = Fraction(1)
    dead = []
    component_steps = 0
    for label, test in events:
        survivors = frozenset(w for w in words if test(w))
        smallest_global = min(smallest_global, Fraction(len(survivors), len(words)))
        children = components(survivors, moves)
        child_by_word = {w: group for group in children for w in group}
        next_masses = defaultdict(Fraction)
        for group, weight in masses.items():
            good = group & survivors
            local = Fraction(len(good), len(group))
            smallest_component = min(smallest_component, local)
            component_steps += 1
            if not good:
                dead.append((label, weight))
                continue
            for child in {child_by_word[w] for w in good}:
                assert child <= group
                next_masses[child] += weight * Fraction(len(child), len(good))
        words, masses = survivors, next_masses
    return smallest_global, smallest_component, sum(masses.values()), dead, component_steps


def prefix_checks():
    # The two anchors have their own 6-bit block, checked independently below.
    raw = guard(0, range(1, 6))
    assert all(all(passes(w, row) for row in raw) == (not w & 1) for w in range(64))
    pins = [(f'guard-{i}', lambda w, row=row: passes(w, row))
            for i, row in enumerate(raw)]
    bitpair = [('first equality clause', lambda w: not (w & 1 and not (w >> 6 & 1))),
               ('second equality clause', lambda w: not (w >> 6 & 1 and not w & 1))]
    moves = tuple(range(1, 64)) + (64,)
    good = trace_order(7, pins + bitpair, moves)
    bad = trace_order(7, bitpair + pins, moves)
    anchor = trace_order(6, pins, tuple(range(1, 64)))
    assert all(s[0] >= Fraction(1, 2) for s in (good, bad, anchor))
    assert good[1] >= Fraction(1, 2) and good[2] == 1
    assert anchor[1] >= Fraction(1, 2) and anchor[2] == 1
    assert bad[1] == 0 and bad[2] == Fraction(1, 2)
    after_equality = components({w for w in range(128) if (w & 1) == (w >> 6)}, moves)
    assert len(after_equality) == 2 and {len(c) for c in after_equality} == {32}
    assert all(len({w & 1 for w in c}) == 1 for c in after_equality)
    gates = guard(0, range(1, 6)) + guard(6, range(7, 12)) + guard(12, range(13,18))
    for x, y in ((12, 18), (19, 20)):
        gates.extend([((x,y,0), (1,0,0)), ((x,y,6), (0,1,0))])
    assert len(gates) == len({frozenset(row[0]) for row in gates}) == 22
    assert {i for sites, _ in gates for i in sites} == set(range(21))
    pair = components({0, 3}, (1, 2))
    assert {len(c) for c in pair} == {1} and len(pair) == 2
    return good, bad, good[4] + bad[4] + anchor[4]


def rewind_checks():
    # Rational unit-circle amplitudes give exact projective trial probabilities.
    count = 0
    for b, a in combinations(range(1, 27), 2):
        c = Fraction(a*a-b*b, a*a+b*b)
        s = Fraction(2*a*b, a*a+b*b)
        assert c*c + s*s == 1
        p = c*c
        # Input |bad>. The P and I-P measurement branches have good amplitudes
        # cs and -cs respectively, without intermediate normalization.
        pair_pass = (c*s)**2 + (-c*s)**2
        assert pair_pass == 2*p*(1-p)
        assert (1-p)/pair_pass == 1/(2*p)
        count += 1
    return count


if __name__ == '__main__':
    good, bad, stages = prefix_checks()
    print('Good order (minimum global fraction, minimum component fraction, completion):',
          *good[:3])
    print('Bad order (same three quantities):', *bad[:3])
    print('Component-stage controls, rewind planes:', stages, rewind_checks())
