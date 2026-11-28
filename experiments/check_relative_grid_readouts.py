"""Check native sign probes, exact relative-sector sums, local repairs and common-menu bounds."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb
from random import Random

from crossed_control_rows_on_the_xor_path import CONTROLS, PrintedXorRing
from planar_cold_clause_partition import planar_augmentation
from planar_rewards_from_printed_rows import read_groups, recover
from relative_readouts_on_frustrated_grids import TiledGrid, physical_repetition
from sat_bit_from_ordered_neutral_cycles import RepeatedCutOrder


def bits(mask, size):
    return tuple((mask >> i) & 1 for i in range(size))


def edge_score(edges, word):
    return sum(w for a, b, t, w in edges if (word[a] ^ word[b]) == t)


def printed_grids():
    groups = words = repairs = 0
    for rows, cols in ((2, 2), (2, 4), (4, 2), (4, 4)):
        n, k = rows*cols, rows*cols//4
        for signs in product((0, 1), repeat=k):
            r = 3
            grid = TiledGrid(rows, cols, signs, r)
            assert grid.width == (24+40*r)*k+4*(4*k-rows-cols)
            ring = PrintedXorRing(grid.width, 200000, 190)
            order = RepeatedCutOrder(grid, ring)
            raw = lambda i: ring.row(order.original(i))
            pairs, singles = read_groups(ring, raw)
            first, _, last = grid.layers
            rewards = recover(grid.width, first, last, (pairs, singles))
            edges = [(*edge, w) for edge, w in zip(grid.cut.edges, grid.multiplicities)]
            assert not singles and rewards.pairs == {(a-1, b-1, s): w for a, b, s, w in edges}
            parity = {(a, b): t for a, b, t, _ in edges}
            for i, j in product(range(rows-1), range(cols-1)):
                a = 1+i*cols+j
                assert parity[a, a+1]^parity[a+1, a+1+cols]^parity[a+cols, a+1+cols]^parity[a, a+cols]
            for mask in range(1 << n) if n <= 8 else (0, 31, 1303, 65535):
                word = (0, *bits(mask, n))
                z = grid.word(word)
                score = sum(z[a] == z[b] for a, b in pairs)//2
                assert score == edge_score(edges, word) and sum(z) == grid.width//2
                assert all(z[a] ^ z[b] for (a, b), _ in first+last)
                words += 1
            for (y, p, f, q), desired in zip(grid.cells, signs):
                touched = [e for e in edges if y in e[:2] or p in e[:2]]
                names = sorted({v for a, b, _, _ in touched for v in (a, b)} | {f, q})
                loads = Counter()
                for values in product((0, 1), repeat=len(names)):
                    word = dict(zip(names, values))
                    if word[y]^word[f] == desired:
                        continue
                    before = edge_score(touched, word)
                    word[y], word[p] = word[f]^desired, word[f]
                    assert edge_score(touched, word)-before >= 3*r-4
                    loads[tuple(word[v] for v in names)] += 1
                    repairs += 1
                assert set(loads.values()) == {2}
            groups += len(pairs)
    return groups, words, repairs


def sector_sums():
    comparisons = prefixes = 0
    for rows, cols in ((2, 2), (2, 4), (4, 2), (4, 4)):
        k = rows*cols//4
        for activity in ((2,) if k == 4 else (F(5, 4), 2)):
            unsigned = None
            for mask in (range(1 << k) if k < 4 else (0, 5, 15)):
                grid = TiledGrid(rows, cols, bits(mask, k), 3)
                fields = {(a, b): tuple(activity**(w*int(z == s)) for z in (0, 1))
                          for (a, b, s), w in zip(grid.cut.edges, grid.multiplicities)}
                diagonals = [(y, f) for y, _, f, _ in grid.cells]
                order, dual, _ = planar_augmentation(set(fields) | set(diagonals))
                edges = [(*edge, w) for edge, w in zip(grid.cut.edges, grid.multiplicities)]
                powers = [activity**s for s in range(1+sum(grid.multiplicities))]
                masses = [0]*(1 << k)
                for word_int in range(1 << (rows*cols)):
                    word = (0, *bits(word_int, rows*cols))
                    sector = sum((word[a]^word[b]) << j for j, (a, b) in enumerate(diagonals))
                    masses[sector] += powers[edge_score(edges, word)]
                for sector, mass in enumerate(masses):
                    pins = dict(zip((order.index(e) for e in diagonals), bits(sector, k)))
                    assert 2*dual.mass([fields.get(e, (1, 1)) for e in order], pins) == mass
                    comparisons += 1
                if unsigned is None:
                    unsigned = masses
                assert masses == [unsigned[v^mask] for v in range(1 << k)]
                for j in range(k):
                    for prefix in range(1 << j):
                        parts = [sum(masses[reply::1 << (j+1)])
                                 for reply in (prefix, prefix+(1 << j))]
                        favored = (mask >> j) & 1
                        assert 2*parts[favored] >= activity**5*parts[1-favored]
                        prefixes += 1
    return comparisons, prefixes


def native_query_checks():
    r, gain = physical_repetition()
    assert gain > 31 and sum(F(3, 4)**i/F(d) for i, d in enumerate((1, 1, 2, 6))) > 2
    rng = Random(94613)
    probes = single_bit = constant = 0
    for copies in (3, r):
        zero = TiledGrid(4, 4, (0,)*4, copies)
        ring = PrintedXorRing(zero.width, 200000, 190)
        layouts = []
        positions = {0, ring.total-1, ring.total-2}
        for signword in product((0, 1), repeat=4):
            order = RepeatedCutOrder(TiledGrid(4, 4, signword, copies), ring)
            def raw(i):
                nonlocal probes
                probes += 1
                return ring.row(order.original(i))
            assert zero.read_signs(ring, raw) == signword
            layouts.append((signword, order))
        for start, stop in zip(zero.term_offsets, zero.term_offsets[1:]):
            j = rng.randrange(start, stop)
            positions.update(4*CONTROLS**2*(2*j+m)+p for m in (0, 1) for p in (0, 1))
        positions.update(2*rng.randrange(order.cross_work, ring.work) for _ in range(12))
        for pos in positions:
            values = {s: o.original(pos) for s, o in layouts}
            axes = [j for j in range(4) if any(values[s] != values[s[:j]+(1-s[j],)+s[j+1:]] for s in values)]
            assert len(axes) <= 1
            single_bit += bool(axes)
            constant += not axes
    return r.bit_length(), gain.numerator//gain.denominator, probes, single_bit, constant


def menu_checks():
    k = 4
    labels = tuple(product((0, 1), repeat=k))
    rho = F(120, 169)
    amplitudes = []
    for s in labels:
        row = []
        for x in labels:
            a = F(1)
            for j in range(k):
                # Both sign and previous outcomes may change the conditional probability.
                wrong, correct = (F(5, 13), F(12, 13)) if (sum(x[:j])+s[-1]) % 3 else (F(7, 25), F(24, 25))
                a *= correct if x[j] == s[j] else wrong
            row.append(a)
        assert sum(t*t for t in row) == 1
        amplitudes.append(row)
    gram = [[sum(u*v for u, v in zip(a, b)) for b in amplitudes] for a in amplitudes]
    for i, j in product(range(1 << k), repeat=2):
        assert gram[i][j] <= rho**((i^j).bit_count())
    domains = 0
    for b in range(k+1):
        for subset in combinations(range(k), b):
            for answer in product((0, 1), repeat=b):
                compatible = [i for i, s in enumerate(labels) if tuple(s[j] for j in subset) == answer]
                assert max(sum(gram[i][j] for j in compatible) for i in compatible) <= (1+rho)**(k-b)
                for guess in labels:
                    for radius in range(k+1):
                        hits = sum(sum(a != c for a, c in zip(labels[i], guess)) <= radius for i in compatible)
                        assert hits <= sum(comb(k-b, j) for j in range(min(radius, k-b)+1))
                domains += 1
    return len(gram)**2, domains


if __name__ == "__main__":
    print("Decoded native crosses, matching words and full local repairs", printed_grids(), flush=True)
    print("Pinned signed planar masses and prefix odds", sector_sums(), flush=True)
    print("Repetition bits, log gain floor, native probes, sensitive and common positions",
          native_query_checks(), flush=True)
    print("Conditional affinity pairs and query subcubes", menu_checks(), flush=True)
