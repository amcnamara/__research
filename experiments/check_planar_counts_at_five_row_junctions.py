"""Check signed planar bins, native positive tables, layer cuts and a failing deletion."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import prod
from random import Random

import networkx as nx

from check_sat_loss_at_five_row_junctions import print_native
from planar_counts_at_five_row_junctions import (
    band_source_bounds, midpoint_log2, native_weights, pair_histogram, planar_source_bounds,
    sign_characters, source_scopes, truth_profile)


def signed(scope, frame):
    return tuple(-v if frame >> i & 1 else v for i, v in enumerate(scope))


def eighth_powers(h):
    a, b, c, d = map(F, h)
    return a*b**3*c**3*d, a*b/(c*d), a*d/(b*c), a*c**3/(b**3*d)


def coefficient_controls():
    checked = 0
    for decorated in (False, True):
        h, den = native_weights(decorated)
        original = tuple(F(x, den) for x in h)
        ratios = eighth_powers(original)
        assert h[0] == min(h) and h[3] == max(h) and 4*h[2] > h[3]
        assert max(h) < min(h)*(1 << 257)
        assert F(2)**-256 < ratios[3] < F(2)**-248
        for frame, x in product(range(8), repeat=2):
            terms = sign_characters(source_scopes((signed((1, 2, 3), frame),)))
            scores = [sum(a*(-1)**sum((x >> (v-1)) & 1 for v in row)
                          for row, a in terms.items() if len(row) == d) for d in range(4)]
            k = (x ^ frame).bit_count()
            assert prod(r**n for r, n in zip(ratios, scores)) == original[k]**8
            assert truth_profile(1, *scores[1:]) == tuple(int(i == k) for i in range(4))
            checked += 1
    return checked


def exhaustive(clauses, decorated):
    names = sorted({abs(v) for row in clauses for v in row})
    index = {v: i for i, v in enumerate(names)}
    terms = sign_characters(source_scopes(clauses))
    masks = [(sum(1 << index[v] for v in scope), a, len(scope)) for scope, a in terms.items()]
    h, den = native_weights(decorated)
    mass, bins = 0, Counter()
    for x in range(1 << len(names)):
        profile = Counter(sum(((x >> index[abs(v)]) & 1) ^ (v < 0) for v in row) for row in clauses)
        mass += prod(h[k]**freq for k, freq in profile.items())
        a, b, c = (sum(coef*(-1)**((x & mask).bit_count()) for mask, coef, n in masks if n == d)
                   for d in (1, 2, 3))
        bins[a, b] += 1
        assert truth_profile(len(clauses), a, b, c) == tuple(profile[k] for k in range(4))
    return F(mass*(1 << (len(clauses)+1)), den**len(clauses)), bins


def finite_counts():
    rng = Random(194321)
    scopes = ((1, 2, 3), (1, 3, 4), (1, 4, 5), (1, 5, 6))
    cases = [[signed((1, 2, 3), f) for f in (i, 7-i)] for i in range(4)]
    for i in range(14):
        locations = scopes[:1+i % 4]
        clauses = [signed(row, rng.randrange(8)) for row in locations]
        if i % 3 == 1:
            clauses += [tuple(-v for v in row) for row in clauses]
        if i % 3 == 2:
            clauses += [signed(row, rng.randrange(8)) for row in locations]
        rng.shuffle(clauses)
        cases.append([tuple(reversed(row)) for row in clauses])
    words = bins = exact = 0
    for case, decorated in product(cases, (False, True)):
        native, reference = exhaustive(case, decorated)
        bound, hist, cubic = planar_source_bounds(case, decorated)
        assert hist == reference and bound[0] <= native <= bound[1]
        if not cubic:
            assert bound == (native, native)
        exact += int(bound[0] == bound[1])
        for period in (1, 2, 15):
            band, _, width = band_source_bounds(case, decorated, period)
            assert band[0] <= native <= band[1] and width <= 3*period
            if period == 15:
                assert band == (native, native)
        words += sum(hist.values())
        bins += len(hist)
    # A pair-only field anchor can fail even though an actual planar source still fits the bands.
    tetrahedron = list(combinations((1, 2, 3, 4), 3))
    try:
        planar_source_bounds(tetrahedron)
    except ValueError as failure:
        assert "nonplanar" in str(failure) or "must be planar" in str(failure)
    else:
        raise AssertionError("the field anchor of K4 is K5")
    true, _ = exhaustive(tetrahedron, False)
    assert band_source_bounds(tetrahedron)[0] == (true, true)
    return len(cases)*2, words, bins, exact


def source_tile(u, v, first, conflict, padding):
    z = first
    bridge = [(u, v, z), (-u, -v, -z)]
    left, right, top = (u, z+1), (z+2, z+3), (z+4, z+5)
    faces = [tuple((1 if (i+j+k) % 2 == 0 else -1)*x for x in (left[i], right[j], top[k]))
             for i, j, k in product(range(2), repeat=3)]
    guards = []
    new = z+6
    for _ in range(padding):
        w, d1, d2 = range(new, new+3)
        guards.append([signed((u, w, d), f) for d, parity in ((d1, 1), (d2, 1 ^ conflict))
                       for f in range(8) if (f & 3).bit_count() % 2 == parity])
        new += 3
    return bridge, faces, guards, new


def grid_fixture(width, height, conflict, padding=4):
    edges = []
    for y, x in product(range(height), range(width)):
        u = 1+y*width+x
        if x+1 < width:
            edges.append((u, u+1))
        if y+1 < height:
            edges.append((u, u+width))
    clauses = []
    new = 1+width*height
    for u, v in edges:
        bridge, faces, guards, new = source_tile(u, v, new, conflict, padding)
        clauses.extend(bridge+faces+[row for group in guards for row in group])
    return clauses, edges


def fixed_mass(clauses, values, h):
    free = sorted({abs(v) for row in clauses for v in row}-values.keys())
    total = 0
    optimum = len(clauses)
    for bits in product((0, 1), repeat=len(free)):
        word = values | dict(zip(free, bits))
        profile = Counter(sum(word[abs(v)] ^ (v < 0) for v in row) for row in clauses)
        total += prod(h[k]**count for k, count in profile.items())
        optimum = min(optimum, profile[0])
    return total, optimum


def native_grid(width, height, conflict, padding, decorated):
    clauses, edges = grid_fixture(width, height, conflict, padding)
    h, den = native_weights(decorated)
    bridge, faces, guards, _ = source_tile(1, 2, 3, conflict, padding)
    internal = []
    for bit in (0, 1):
        terms = [fixed_mass(group, {1: bit}, h) for group in (faces, *guards)]
        assert [n for _, n in terms] == [0]+[int(conflict)]*padding
        internal.append(prod(w for w, _ in terms))
    assert internal[0] == internal[1]
    kernel = {}
    for a, b in product((0, 1), repeat=2):
        kernel[a, b], best = fixed_mass(bridge, {1: a, 2: b}, h)
        assert best == 0
    grid = sum(prod(kernel[x[u-1], x[v-1]] for u, v in edges)
               for x in product((0, 1), repeat=width*height))
    s = len(clauses)
    return F((1 << (s+1))*internal[0]**len(edges)*grid, den**s)


def growing_controls():
    reports = []
    for width, height, no, pad, decorated in ((2, 1, False, 1, False), (2, 1, True, 4, True),
                                             (2, 2, False, 4, False), (2, 2, True, 4, False)):
        clauses, edges = grid_fixture(width, height, no, pad)
        s = len(clauses)
        scopes = source_scopes(clauses)
        assert all(max(frames.values()) == 1 for frames in scopes.values())
        assert nx.check_planarity(nx.Graph(pair for scope in scopes for pair in combinations(scope, 2)))[0]
        terms = sign_characters(scopes)
        assert not any(len(scope) == 1 for scope in terms)
        assert len([scope for scope in terms if len(scope) == 3]) == 8*len(edges)
        literal = native_grid(width, height, no, pad, decorated)
        bounds, hist, cubic = planar_source_bounds(clauses, decorated)
        assert cubic == 8*len(edges)
        assert bounds[0] <= literal <= bounds[1] < bounds[0]*(1 << (18*s-1))
        band, _, _ = band_source_bounds(clauses, decorated)
        assert band == (literal, literal)
        root, last, native = print_native(clauses, decorated)
        assert root == 1+max(abs(v) for row in clauses for v in row)
        assert sum(map(len, native)) == (19+6*decorated)*s
        assert last == root+(10+3*decorated)*s
        if no:
            assert pad*len(edges)*32 >= 3*s
        normalized = midpoint_log2(tuple(w/((1 << (s+1))*(36 if decorated else 18)**s) for w in bounds))
        assert (normalized < -9*s) == no
        reports.append((s, len(edges), len(hist), cubic, normalized))
    return reports


def chain_mass(size, table):
    state = [1, 1]
    for _ in range(size):
        state = [sum(state[a]*(table[a+b]+table[a+b+1]) for a in (0, 1)) for b in (0, 1)]
    return sum(state)


def chain_failures():
    reports = []
    for decorated in (False, True):
        h, denominator = native_weights(decorated)
        # Since 2^-32 < r3 < 2^-31, these positive tables bound both tilted sums below.
        removed = [F(w, 1 << 32) if k % 2 else F(w*(1 << 31)) for k, w in enumerate(h)]
        inverse = [F(w*(1 << 31)) if k % 2 else F(w, 1 << 32) for k, w in enumerate(h)]
        for s in (1, 4, 32):
            clauses = [(i+1, i+2, s+2+i) for i in range(s)]
            total = chain_mass(s, h)
            bound, cut, peak = band_source_bounds(clauses, decorated)
            native = F((1 << (s+1))*total, denominator**s)
            assert bound[0] <= native <= bound[1] < bound[0]*(1 << (18*s-1))
            if s == 32:
                assert cut > 0
            over = chain_mass(s, removed)/total
            moment = over*chain_mass(s, inverse)/total
            assert over > F(2)**(27*s-1) and moment > F(2)**(56*s-2)
            reports.append((decorated, s, cut, peak, midpoint_log2((over, over)),
                            midpoint_log2((moment, moment))))
    return reports


def all_unpaired_strip():
    cols = 20
    rng = Random(256)
    cells = []
    for c in range(cols-1):
        a, b, d, e = range(2*c+1, 2*c+5)
        cells.append([signed((a, b, e), rng.randrange(8)), signed((a, d, e), rng.randrange(8))])
    clauses = [row for cell in cells for row in cell]
    h, den = native_weights(False)
    state = [1]*4
    comparisons = 0
    for c, cell in enumerate(cells):
        nxt = [0]*4
        for left, right in product(range(4), repeat=2):
            bits = left | (right << 2)
            mult = 1
            for row in cell:
                k = sum(((bits >> (abs(v)-2*c-1)) & 1) ^ (v < 0) for v in row)
                mult *= h[k]
                comparisons += 1
            nxt[right] += state[left]*mult
        state = nxt
    s = len(clauses)
    true = F((1 << (s+1))*sum(state), den**s)
    bound, cut, width = band_source_bounds(clauses)
    assert cut and bound[0] <= true <= bound[1] < bound[0]*(1 << (18*s-1))
    return s, comparisons, cut, width, midpoint_log2((bound[1]/bound[0], bound[1]/bound[0]))


def nonplanar_cancellation():
    clauses = []
    new = 7
    for u, v in product((1, 2, 3), (4, 5, 6)):
        for p in (0, 1):
            clauses.extend(signed((u, v, new), f) for f in range(8) if (f & 3).bit_count() % 2 == p)
            new += 1
    clauses.append((1, new, -new-1))
    graph = nx.Graph(pair for scope in source_scopes(clauses) for pair in combinations(scope, 2))
    assert not nx.check_planarity(graph)[0]
    s, q = len(clauses), len(graph)
    for decorated in (False, True):
        h, den = native_weights(decorated)
        r0 = h[0]*h[1]**3*h[2]**3*h[3]
        single = h[0]+3*h[1]+3*h[2]+h[3]
        native = F((1 << (s+1+q-3))*r0**9*single, den**s)
        interval, hist, cubic = planar_source_bounds(clauses, decorated)
        assert interval == (native, native) and cubic == 1 and sum(hist.values()) == 1 << q
    return s, q, cubic, len(hist)


if __name__ == "__main__":
    print("signed clause identities", coefficient_controls())
    print("finite models, source words, planar bins, exact envelopes", finite_counts())
    print("grid source size, edges, occupied bins, cubic mass, normalized log centers", growing_controls())
    print("decoration, chain length, cuts, width and certified lower log ratios", chain_failures())
    print("unpaired strip clauses, literal transfer entries, cut clauses, width, log interval ratio",
          all_unpaired_strip())
    print("nonplanar source clauses, named spins, residual mass and planar bins", nonplanar_cancellation())
