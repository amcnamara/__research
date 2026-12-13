"""Membership comparison, complete rank, and finite fair-tape correction."""

from fractions import Fraction as F
from itertools import product

import numpy as np

from check_two_tied_marks_with_two_released_syndrome_taps import (
    audit_pairs, rhs_masks, syndrome, variation,
)
from two_syndrome_positions_for_three_distinct_sat_answers import (
    Source, ThreeAnswers, fair_budget, sample_at_two_fifths,
)


def tiny(yes, long):
    """Supply forms and triples to the constructor, reserving lifts for testing."""
    odd = sum(3 << (3*i) for i in range(5))
    live = sum(6 << (3*i) for i in range(1 if yes else 5))
    checks = tuple((1 << i) ^ ((odd >> i) & 1) ^ (((live >> i) & 1) << 2)
                   for i in range(16) if i not in (0, 2))
    total, marker = 4, 1
    if long:
        for i, check in enumerate(checks):
            if i % 2:
                total ^= check
            else:
                marker ^= check
        assert min(total.bit_count(), marker.bit_count()) > 3
    triples = tuple((3*i, 3*i+1, 3*i+2) for i in range(5))
    return Source(16, checks, total, marker, triples), odd, live


def rank_check(rows, rhs):
    basis = {}
    tests = set()
    for raw, r in zip(rows, rhs, strict=True):
        eq = set(map(int, raw))
        while eq:
            piv = max(eq)
            if piv not in basis:
                basis[piv] = eq, r
                break
            sub, s = basis[piv]
            eq ^= sub
            r ^= s
        else:
            if r:
                tests.add(r)
    return len(basis), tests


def number(bits):
    return int.from_bytes(np.packbits(bits, bitorder="little").tobytes(), "little")


def test_input(truth, long=False):
    src, odd, active = zip(*(tiny(x, long) for x in truth))
    if long:
        try:
            ThreeAnswers(src, k=900)
        except ValueError as exc:
            assert exc.args[1:] == (1446, 14400)
        else:
            raise AssertionError("the short repeat count must fail the budget test")
    m = ThreeAnswers(src, k=None if long else 900)
    rows, n = m.rows, m.size
    single, rhs = rhs_masks(rows, m.pad, *m.free)
    shift = syndrome(rows, single)
    rank, tests = rank_check(rows, rhs)
    cyclic = (n-m.pad) % 3 == 0
    assert not tests and n-rank == m.groups + 2 + 2*cyclic
    u, v = audit_pairs(rows, m.starts)
    if cyclic:
        for pattern in ([1, 1, 0], [1, 0, 1], [0, 1, 1]):
            pad = np.zeros(n, dtype=np.uint8)
            pad[m.pad:] = np.tile(pattern, (n-m.pad)//3)
            assert not any(syndrome(rows, pad))
            assert pad.sum() > 2

    minima = [n+1]*8
    marked = n+1
    witnesses = {}
    for h in product((0, 1), repeat=3):
        code = (h[0] ^ h[2]) + 2*(h[1] ^ h[2])
        for mark in (0, 1):
            x = m.lift([a*q ^ b*mark for a, b, q in zip(active, odd, h, strict=True)])
            assert x[m.marker] == mark and not x[v].any() and not x[m.pad:].any()
            assert int(x[u].sum()) == code.bit_count()
            # In the kernel, the 111 activation and common marker are independent
            # even after quotienting out the free u,v and pad flips.
            if not code:
                assert np.any(x[:m.starts[0]]) == bool(mark or h[0])
                if mark:
                    marked = min(marked, int(x.sum()))
            for translate in (0, 1):
                g = code+4*translate
                w = x ^ (single*translate)
                assert syndrome(rows, w) == bytearray((r & g).bit_count() % 2 for r in rhs)
                price = int(w.sum())
                if price < minima[g]:
                    minima[g] = price
                    witnesses[g] = w
                if mark or sum(h) > 1 or any(q and not ok for q, ok in zip(h, truth)):
                    assert price > m.t
                else:
                    assert price <= m.t
    assert marked > 2*m.t
    assert minima[4:] == [c+1 for c in minima[:4]]
    support = [g for g in range(4) if max(minima[g], minima[g+4]) <= m.t]
    assert support == [0]+[i+1 for i, ok in enumerate(truth) if ok]

    # Exercise the physical sampler on a prescribed successful correction tape
    # for every possible default. Two zero words fail the mate condition.
    width, unit, reserve = fair_budget(n)
    assert 3*unit + reserve < 1 << width
    assert F(unit, 1 << width) + F(reserve, 1 << (width+2*n)) > F(2, 15)
    for default in support:
        zero = syndrome(rows, witnesses[default])

        def call(ticket, x=0, y=0):
            tape = iter([(width, ticket), (n, x), (n, y)])

            def bits(k):
                length, value = next(tape)
                assert k == length and 0 <= value < (1 << k)
                return value

            return sample_at_two_fifths(rows, m.free, zero, shift, bits)

        for i in range(3):
            result = call(i*unit)
            assert result == syndrome(rows, witnesses[default ^ (i+1)])
        assert call(3*unit+reserve) == zero
        assert call(3*unit, 0, 0) == zero
        for g in support:
            result = call(3*unit, number(witnesses[g]), number(witnesses[g+4]))
            assert result == syndrome(rows, witnesses[g])
    print("long, truths, size, D, rank, free, radius, marked, minima, support",
          long, truth, n, m.fixed, rank, m.free, m.t, marked, minima, support)
    return tuple(support)


def endpoint():
    # A four-bit joint witness gives a nondefault answer or no correction.
    # Check every histogram, regardless of the assignment of witnesses.
    n = 4
    width, unit, reserve = fair_budget(n//2)
    b = F(unit, 1 << width)
    assert b < F(2, 15)
    worst = {}
    trials = 0
    event_max = [F(0)]*8
    for counts in product(range((1 << n)+1), repeat=3):
        if sum(counts) > 1 << n:
            continue
        trials += 1
        law = [b + F(reserve*c, 1 << (width+n)) for c in counts]
        law.insert(0, 1-sum(law))
        weights = [True]+[c > 0 for c in counts]
        target = [F(c, sum(weights)) for c in weights]
        err = variation(law, target)
        assert err <= F(2, 5)
        # Any event can be complemented to have value zero at the known setting.
        for mask in range(1, 8):
            c = mask.bit_count()
            rho = F(c, 2*(c+1))
            hits = sum(t for j, t in enumerate(counts) if (mask >> j) & 1)
            out = F(int((1 << width)*rho), 1 << width) + F(reserve*hits, 1 << (width+n))
            mean = sum(target[j+1] for j in range(3) if (mask >> j) & 1)
            event_max[mask] = max(mean, event_max[mask])
            assert abs(out-mean) <= rho
        size = sum(weights)
        worst[size] = max(err, worst.get(size, 0))
    raw = [1-3*b, b, b, b]
    assert variation(raw, [F(1, 3)]*3+[0]) > F(2, 5)
    assert trials == 969
    assert event_max == [F(i.bit_count(), i.bit_count()+1) for i in range(8)]
    print("maximum frequencies of the eight events vanishing at the default", event_max)
    print("joint-witness histograms, rounded worst by support size", trials, worst)


def one_prune(bits, supports):
    truth = tuple(any(bits[j] for j in range(1, 4) if j != i) for i in range(1, 4))
    support = supports[truth]
    if len(support) == 3:
        # This costs 119/300 in TV, one tick below the obstruction.
        p = [180, 39, 39, 39]
        p[support[1]], p[support[2]] = 40, 41
    else:
        p = [181, 39, 40, 40]
    assert sum(p) == 300
    assert variation([F(x, 300) for x in p],
                     [F(i in support, len(support)) for i in range(4)]) < F(2, 5)
    drop = 0 if p[0] < 180 else max((1, 2, 3), key=p.__getitem__)
    assert not (bits[drop] and sum(bits) == 1)
    return drop


def prune_all(supports):
    table = {bits: one_prune(bits, supports) for bits in product((0, 1), repeat=4)}
    count = 0
    for old in range(1 << 16):
        candidates = [0]
        for level in range(3, -1, -1):
            candidates = [2*i+b for i in candidates for b in range(2)]
            while len(candidates) >= 4:
                group = tuple(int(bool((old >> (i << level)) & ((1 << (1 << level))-1)))
                              for i in candidates[:4])
                candidates.pop(table[group])
                count += 1
        assert any(old >> i & 1 for i in candidates) == bool(old)
    print("all Boolean truth tables on four inputs, prunings", 1 << 16, count)


if __name__ == "__main__":
    endpoint()
    profiles = {t: test_input(t) for t in product((0, 1), repeat=3)}
    assert len(set(profiles.values())) == 8
    test_input((1, 0, 1), True)
    prune_all(profiles)
