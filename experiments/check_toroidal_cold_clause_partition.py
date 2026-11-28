"""Compare four signed torus Pfaffians and native old-word draws with literal spin words."""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import prod
from random import Random
import networkx as nx

from boundary_spin_word import pfaffian as recursive_pfaffian
from check_affine_xor_path_evidence import direct_loss
from check_planar_cold_clause_partition import pair_rows, rank
from neutral_pair_entropy_sat import compile_neutral_sat
from toroidal_cold_clause_partition import COLD, SquareTorus, TorusClauseLoss, integer_pfaffian


def grid_shape(h, w):
    return SquareTorus([[1+i*w+j for j in range(w)] for i in range(h)])


def torus_clauses(grid, no, preferred=(), gauge=None):
    preferred = set(preferred)
    rows, fresh = [], max(grid.names)+1
    for e, (a, b) in enumerate(grid.edges):
        if e % 3 == 2:
            continue
        wrong = tuple((u,v) for u,v in product((0,1), repeat=2) if (u ^ v) != (e in preferred))
        corners = tuple(product((0, 1), repeat=2))+wrong if no else wrong*3
        for z in corners:
            rows.extend(pair_rows(a, b, z, fresh))
            fresh += 1
    if gauge:
        rows = [tuple(-v if gauge.get(abs(v), 0) else v for v in row) for row in rows]
    return tuple(rows)


def flat_words(grid):
    n = len(grid.names)
    pairs = [(a-1, b-1) for a, b in grid.edges]
    reps = [sum((int(s & c).bit_count() % 2) << i for i, c in enumerate(grid.crossings)) for s in range(4)]
    result = [[] for _ in range(4)]
    for spin in range(0, 1 << n, 2):
        zero = sum((((spin >> a) ^ (spin >> b)) & 1) << i for i, (a,b) in enumerate(pairs))
        for tag, rep in enumerate(reps):
            result[tag].append(zero ^ rep)
    return result


def pfaffian_controls(rng):
    tested = 0
    for n in range(0, 12, 2):
        for _ in range(30):
            a = [[0]*n for _ in range(n)]
            for i in range(n):
                for j in range(i+1, n):
                    a[i][j] = rng.choice((-3, 0, 0, 0, 2, 4))
                    a[j][i] = -a[i][j]
            assert integer_pfaffian(a) == recursive_pfaffian(a)
            tested += 1
    return tested


def signed_controls(rng):
    grid = grid_shape(3, 3)
    joins = grid.joins
    unit = [(1, 1)]*len(grid.edges)
    raw = joins.pfaffians(unit)
    assert raw == [512, 512, -512, 512]
    assert joins.sectors(unit) == (256,)*4
    assert sum(map(abs, raw))/4 == 512
    words = flat_words(grid)
    for tag, bank in enumerate(words):
        held = bank[-1]
        pins = {e: (held >> e) & 1 for e in range(len(grid.edges))}
        observed = joins.pfaffians(unit, pins)
        assert observed == [joins.signs[tag]*(1-2*((twist & tag).bit_count() % 2)) for twist in range(4)]
        assert joins.sectors(unit, pins) == tuple(int(j == tag) for j in range(4))
    comparisons = empty = shifted = 0
    for trial in range(28):
        fields = [(Fraction(rng.randrange(1, 6), rng.randrange(1, 4)),
                   Fraction(rng.randrange(1, 6), rng.randrange(1, 4))) for _ in grid.edges]
        picks = rng.sample(range(len(fields)), trial % 7)
        pins = {e: rng.randrange(2) for e in picks}
        preferred = {e for e in range(len(fields)) if rng.randrange(2)}
        if trial % 5 == 0:
            fields[0] = (0, fields[0][1])
        if trial == 1:
            pins = {e: 1 for e in joins.rotations[0]}
        if trial == 2:
            fields[-1] = (0, 0)
        masks = sum(1 << e for e in pins)
        bits = sum(v << e for e, v in pins.items())
        def weighted(word):
            return prod(f[(word >> j) & 1] for j, f in enumerate(fields))
        exact = [sum(weighted(z) for z in bank if z & masks == bits) for bank in words]
        assert joins.sectors(fields, pins) == tuple(exact)
        shift = 0
        for e in preferred:
            shift ^= joins.labels[e]
        preference = sum(1 << e for e in preferred)
        defect = [sum(weighted(z ^ preference) for z in words[j ^ shift] if (z ^ preference) & masks == bits)
                  for j in range(4)]
        assert joins.defect_sectors(fields, preferred, pins) == tuple(defect)
        empty += sum(x == 0 for x in exact)
        comparisons += 4
        shifted += 4
    return tuple(map(int, raw)), comparisons, shifted, empty


def histogram_controls(rng):
    checks = draws = literal = 0
    odds = []
    for h, w in ((3,3), (3,4)):
        grid = grid_shape(h,w)
        words = flat_words(grid)
        original = [i for i in range(len(grid.edges)) if i % 3 != 2]
        seam = {i for i in original if grid.crossings[i] & 2}
        gauges = {}
        all_rows = []
        for no in (False, True):
            preference = seam if no else set()
            rows = torus_clauses(grid, no, preference)
            if not gauges:
                gauges = {abs(v): rng.randrange(2) for row in rows for v in row}
            signed = torus_clauses(grid, no, preference, gauges)
            all_rows.append(signed)
            model = TorusClauseLoss(signed, grid)
            pref = sum(((e in preference) ^ gauges[a] ^ gauges[b]) << e
                       for e, (a,b) in enumerate(grid.edges) if e in original)
            edge_mask = sum(1 << e for e in original)
            factor = 1 << (1+6*len(original))
            for j in range(5):
                pins = {e:rng.randrange(2) for e in rng.sample(range(len(grid.edges)), j)}
                if j == 2:
                    pins = {e:1 for e in grid.joins.rotations[0]}
                values = model.sector_histograms(pins)
                if no and not pins:
                    defect_counts = (h, 0, h*w*(w-1))
                    for excess, count in enumerate(defect_counts):
                        loss = len(original) + w + excess
                        assert values[0].get(8*loss, 0) == factor*count
                mask = sum(1 << e for e in pins)
                value = sum(v << e for e, v in pins.items())
                for tag, bank in enumerate(words):
                    expected = Counter()
                    for z in bank:
                        if z & mask == value:
                            diff = ((z ^ pref) & edge_mask).bit_count()
                            cost = int(no)*len(original)+(1 if no else 3)*diff
                            expected[8*cost] += factor
                    assert expected == values[tag]
                    checks += 1
                if j in (0, 1) and h == w:
                    cut = (len(signed)-1)//16 if not no else None
                    word = model.draw(Fraction(1) if not no else COLD, rng, pins=pins, max_loss=cut)
                    cost = direct_loss(signed, word)
                    assert values[0][8*cost] and all((word[grid.edges[e][0]] ^ word[grid.edges[e][1]]) == v
                                                    for e, v in pins.items())
                    assert cut is None or cost <= cut
                    draws += 1
            for _ in range(20):
                x = {v:rng.randrange(2) for v in model.names}
                z = sum((x[a]^x[b]) << e for e, (a,b) in enumerate(grid.edges))
                d = ((z ^ pref) & edge_mask).bit_count()
                assert direct_loss(signed, x) == int(no)*len(original)+(1 if no else 3)*d
                literal += 1
            if h == w:
                counts = model.histogram()
                assert min(counts) == int(no)*(len(original)+w)
                if no:
                    assert not model.partition(max_loss=(len(signed)-1)//16)
                inst = compile_neutral_sat(signed)
                p, k = len(inst.baseline_bits), inst.rounds.width
                reference = Fraction(1,1 << p)+(1 << p)*model.partition()
                envelope = 1 << ((k+199)//200)
                relevant = reference*envelope if no else reference/envelope
                assert relevant < Fraction(1,1 << (4*p//5)) if no else relevant > 1 << (4*p//5)
                assert relevant < Fraction(1,1 << 940) if no else relevant > 1 << 1049
                odds.append((p, k, relevant.numerator.bit_length()-relevant.denominator.bit_length()))
        assert all(tuple(map(abs, a)) == tuple(map(abs, b)) for a,b in zip(*all_rows, strict=True))
    return checks, draws, literal, odds


def geometry_controls():
    grid = grid_shape(3, 3)
    banks = flat_words(grid)
    original = sum(1 << e for e in range(len(grid.edges)) if e % 3 != 2)
    for tag, words in enumerate(banks):
        for word in words:
            assert min(((word ^ other) & original).bit_count() for other in banks[0]) == 3*tag.bit_count()
    seam = sum(1 << e for e, cross in enumerate(grid.crossings) if cross & 2 and e % 3 != 2)
    sectors = [Counter(((z ^ seam) & original).bit_count() for z in v) for v in banks]
    q = COLD
    masses = [sum(n*q**j for j,n in c.items()) for c in sectors]
    probability = masses[0]/sum(masses)
    assert q**3/4 <= probability <= Fraction(4*9,3)*(3*q)**3/(1-3*q)
    assert (1 << 766) < 1/probability < (1 << 767)
    assert [(min(c),c[min(c)]) for c in sectors] == [(3,3),(6,51),(0,1),(3,3)]
    ranks = []
    for side in (4, 6, 8, 16):
        torus = grid_shape(side, side)
        edges = [i for i in range(len(torus.edges)) if i%3 != 2]
        graph = nx.Graph(torus.edges[i] for i in edges)
        assert not nx.is_planar(graph)
        seam_x = [i for i in edges if torus.crossings[i] & 1]
        seam_y = [i for i in edges if torus.crossings[i] & 2]
        graph.remove_edges_from(torus.edges[i] for i in seam_y)
        assert nx.is_planar(graph)
        def deleted_rank(items):
            return rank(sum(1 << (v-1) for v in torus.edges[e]) for e in items)
        assert deleted_rank(seam_y) == side and deleted_rank(seam_x+seam_y) == 2*side-1
        ranks.append((side, side, 2*side-1))
    return sum(map(len,banks)), [(min(c),c[min(c)]) for c in sectors], ranks


def main():
    rng = Random(301475)
    print("Signed Pfaffian controls", pfaffian_controls(rng), flush=True)
    print("Torus signs, raw and defect-sector comparisons, zero pinned masses", signed_controls(rng), flush=True)
    print("Pinned histograms, old-word draws, literal assignments and physical odds", histogram_controls(rng), flush=True)
    print("Exact edit distances, frustrated-sector minima and seam ranks", geometry_controls(), flush=True)


if __name__ == "__main__":
    main()
