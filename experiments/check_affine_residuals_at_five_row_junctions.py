"""Exact source, native word, Walsh restriction, and opposite-promise controls."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from math import isqrt, prod
from random import Random

from affine_residuals_at_five_row_junctions import (
    AffineResidual, complete_pins, independent_pins, original_promise_score,
    parity, pin, scaled_loss, under_threshold,
)
from check_parity_scores_at_five_row_junctions import integer_log2, realize_source_word
from equality_sign_queries import rank
from parity_scores_at_five_row_junctions import COLD, SourcePackets, thermal_table, with_native_scale
from signed_pair_summaries_on_affine_sat import clauses_for


def clause_truth(row, word):
    return sum(((word >> (abs(v)-1)) & 1) ^ (v < 0) for v in row)


def verified_tables():
    rng = Random(16592)
    words = restrictions = cases = 0
    outcomes = Counter()
    for n in range(4, 9):
        all_scopes = list(combinations(range(1, n+1), 3))
        for _ in range(50):
            rng.shuffle(all_scopes)
            m = rng.randrange(min(n+2, len(all_scopes)-1)+1)
            e = rng.randint(1, min(15, len(all_scopes)-m))
            rows = clauses_for(all_scopes[:m], rng.getrandbits(m))
            rows.extend(tuple(v if rng.randrange(2) else -v for v in scope)
                        for scope in all_scopes[m:m+e])
            data = SourcePackets.recognize(rows)
            # Use compact names also in raw evaluations, including unused labels.
            compact = {v: i+1 for i, v in enumerate(data.names)}
            residual = [tuple(compact[abs(v)] if v > 0 else -compact[abs(v)] for v in row)
                        for row in data.ordinary]
            fiber = AffineResidual.from_source(data)
            if fiber is None:
                outcomes['inconsistent'] += 1
                continue
            table = fiber.table
            d = len(fiber.directions)
            losses = []
            for z in range(1 << d):
                raw = fiber.lift(z)
                assert all(parity(raw & h) == b for h, b in data.equations)
                value = sum(clause_truth(row, raw) == 0 for row in residual)
                losses.append(value)
                assert scaled_loss(table, z) == 8*value
                words += 1
            assert table.get(0, 0)*(1 << d) == 8*sum(losses)
            basis, chosen = independent_pins(table)
            size = len(table)-int(0 in table)
            if size:
                p = len(basis)
                assert len(chosen)*(2*size-p) >= p*p
                span = [0]
                for h in chosen:
                    span += [v ^ h for v in span]
                assert set(table).intersection(span)-{0} == set(chosen)
                z = complete_pins(table, [(h, int(table[h] > 0)) for h in chosen])
                assert scaled_loss(table, z) <= table.get(0, 0)-sum(abs(table[h]) for h in chosen)
            for h in range(1, 1 << d):
                for b in (0, 1):
                    t = pin(table, h, b)
                    conditioned = [8*v for i, v in enumerate(losses) if parity(i & h) == b]
                    assert t.get(0, 0)*len(conditioned) == sum(conditioned)
                    restrictions += 1
            for limit in range(1, max(5, 4*max(losses)+2)):
                answer = under_threshold(table, limit)
                assert (answer is not None) == (32*min(losses) < 3*limit)
                if answer is not None:
                    assert 32*losses[answer] < 3*limit
                cases += 1
            outcomes['nonconstant' if size else 'constant'] += 1
    return words, restrictions, cases, dict(outcomes)


def exact_score(source, table, floor):
    """Enclose the normalized mass by rounding every positive native factor outwards."""
    m, e = len(source.equations), len(source.ordinary)
    positions = {v: i+1 for i, v in enumerate(source.names)}
    ordinary = [tuple(positions[abs(v)] if v > 0 else -positions[abs(v)] for v in row)
                for row in source.ordinary]
    hist = Counter()
    for word in range(1 << len(source.names)):
        f = sum(parity(mask & word) != b for mask, b in source.equations)
        counts = [0]*4
        for row in ordinary:
            counts[clause_truth(row, word)] += 1
        hist[f, tuple(counts)] += 1
    factors = [table[0]*table[2]**3/(table[1]**3*table[3]*COLD)]
    factors += [v/(floor*COLD**(i == 0)) for i, v in enumerate(table)]
    bounds = []
    for rounding in (F.__floor__, F.__ceil__):
        values = [rounding(v*(1 << 24)) for v in factors]
        total = 0
        for (f, counts), mult in hist.items():
            shift = 280*(m+e)-256*(f+counts[0])-24*(f+e)
            mass = values[0]**f*prod(v**k for v, k in zip(values[1:], counts))
            total += (mult*mass) << shift
        bounds.append(F(total, 1 << (280*(m+e))))
    return bounds


def promise_intervals():
    scopes = list(combinations(range(1, 12), 3))
    rows = [sum(1 << (v-1) for v in scope) for scope in scopes]
    image = [sum(parity(m & x) << i for i, m in enumerate(rows)) for x in range(1 << 11)]
    far = 0x4fce6605b838af4ae64168cf4b80a5870f0d4d527
    assert min((far ^ v).bit_count() for v in image) == 63
    results = []
    for y in (0, far):
        source_rows = clauses_for(scopes, y)
        for e in (0, 1):
            original = source_rows[:]
            if e:
                original[0:4] = [original[0]]
            s = len(original)
            data = SourcePackets.recognize(original)
            minimum = min(sum(clause_truth(row, x) == 0 for row in original) for x in range(1 << 11))
            assert not y or 32*minimum >= 3*s
            assert (minimum == 0) == (y == 0)
            for decorated in (False, True):
                word, envelope = original_promise_score(data, decorated)
                assert (word is not None) == (minimum == 0)
                if word is not None:
                    assert 32*sum(clause_truth(row, word) == 0 for row in original) < 3*s
                exact = exact_score(data, thermal_table(decorated), 36 if decorated else 18)
                actual = with_native_scale(integer_log2(exact[0]), integer_log2(exact[1])+1,
                                           len(scopes)-e, e, decorated)
                middle = sum(envelope)/2
                assert envelope[1]-envelope[0] < 18*s
                assert actual[0] >= envelope[0]-1 and actual[1] <= envelope[1]+1
                assert max(middle-actual[0], actual[1]-middle) < 9*s
                results.append((minimum, s, decorated))
    assert len(results) == 8
    return results


def larger_mixes():
    ratios = []
    for m, e in [(1, 12+i) for i in range(4)]+[(4, 68)]:
        core = [(1, 2+2*i, 3+2*i) for i in range(m)]
        ordinary = [(1 if i % 2 else -1, 2+2*m+2*i, -(3+2*m+2*i)) for i in range(e)]
        original = clauses_for(core, 0)+ordinary
        source = SourcePackets.recognize(original)
        fiber = AffineResidual.from_source(source)
        assert set(fiber.local_ranks) == {3} and fiber.table[0] == e
        basis, pins = independent_pins(fiber.table)
        assert len(basis) >= e and F(e, m) < F(52, 3)
        word, envelope = original_promise_score(source, False)
        assert word is not None and 32*sum(clause_truth(row, word) == 0 for row in original) < 3*len(original)
        assert envelope[1]-envelope[0] < 18*len(original)
        ratios.append((m, e, len(basis), len(pins)))
    return ratios


def hadamard():
    # At regular degree 1536 the entropy radius gives the original 3s/32
    # source gap even when e=m, with linear dual distance on growing cores.
    assert 32**512 < 2**511 * 15**240 * 17**272
    assert F(11, 4)**5*768**3 < 2**38
    assert 252*F(15, 32)-F(1, 512) > 18*5
    assert F(3, 16)/1536 == F(1, 8192)
    controls = []
    for side in (16, 256):
        root = isqrt(side)
        bent = [parity((b & (b >> 1)) & 0x55) for b in range(side)]
        amplitudes = []
        for a in range(side):
            row = [parity(a & b) for b in range(side)]
            assert sum(1-2*i for i in row) == (0 if a else side)
            amplitudes.append(sum(1-2*(i ^ j) for i, j in zip(row, bent)))
        assert {abs(v) for v in amplitudes} == {root}
        minimum = (side**3-side*sum(map(abs, amplitudes)))//2
        e = 0 if side == 16 else side**3
        s = 4*side**3+e
        assert 32*minimum == 3*s
        literal = 0
        if side == 16:
            scopes = [(a+1, side+b+1, 2*side+c+1)
                      for a in range(side) for b in range(side) for c in range(side)]
            far = sum((parity(a & b) ^ (c & 1)) << (a*side**2+b*side+c)
                      for a in range(side) for b in range(side) for c in range(side))
            word = (sum(int(v < 0) << a for a, v in enumerate(amplitudes))
                    | sum(v << (side+b) for b, v in enumerate(bent))
                    | sum((c & 1) << (2*side+c) for c in range(side)))
            rows = clauses_for(scopes, far)
            assert far.bit_count()*2 == side**3
            assert sum(clause_truth(row, word) == 0 for row in rows) == minimum
            literal = sum(realize_source_word(rows, word, dec) for dec in (False, True))
        controls.append((side, minimum, s, literal))
    return controls


if __name__ == '__main__':
    print('Exhaustive fiber words, restricted means and passing searches:', verified_tables(), flush=True)
    print('Actual promised finite native intervals:', promise_intervals(), flush=True)
    print('Rank-three endpoint and extensive overshoot fixtures:', larger_mixes(), flush=True)
    print('Hadamard controls (side, minimum, source clauses, literal rows scored):', hadamard())
