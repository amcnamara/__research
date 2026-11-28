"""Finite Hall cuts, full native lifts, and all-width winding transport certificates."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from random import Random

from check_affine_xor_path_evidence import direct_loss
from check_periodic_winding_repair_profiles import CYCLE
from check_toroidal_cold_clause_partition import grid_shape, torus_clauses
from clipped_winding_repairs_on_the_cold_torus import axis_distance
from exact_transport_of_four_row_winding_records import FiniteWindingTransport, TorusOrbits, columns, packed
from near_double_width_winding_transport import COLD, NearDoubleWidthEditor, best_interval, excess, lower_parent
from replica_exchange_on_four_row_winding_records import exchange, minimum_disagreement_cycle, pinned
from straight_walls_on_the_cold_torus import column_defects
from toroidal_cold_clause_partition import TorusClauseLoss


def native_model(w):
    grid = grid_shape(4, w)
    clauses = torus_clauses(grid, True, {i for i, s in enumerate(grid.crossings) if s & 2})
    return clauses, TorusClauseLoss(clauses, grid)


def finite():
    rng = Random(1305)
    for w, failed, passed in ((3, 5, 7), (4, 8, 10)):
        source, target = [TorusOrbits(w, c) for c in range(2)]
        for orb in (source, target):
            sizes = Counter(orb.owner)
            assert [sizes[i] for i in range(len(orb.roots))] == orb.sizes
            assert all(orb.loss(2*i) == orb.energy[tag] for i, tag in enumerate(orb.owner))
        cut = FiniteWindingTransport(source, target, COLD, failed)
        assert cut.cut is not None
        control = (12, 3, 0) if w == 3 else (14, 15, 1, 0)
        tag = target.owner[packed(control)//2]
        neighbors = {source.owner[(packed(control)^h)//2] for h in cut.allowed}
        assert cut.demand[tag] > sum(cut.supply[i] for i in neighbors)
        if w == 4:
            assert target.sizes[tag] == 16 and target.energy[tag] == 12
            histogram = Counter()
            for i in neighbors:
                histogram[source.energy[i]] += source.sizes[i]
            assert histogram == {8: 2, 10: 176, 12: 472, 14: 944, 16: 1028, 18: 256}
        transport = FiniteWindingTransport(source, target, COLD, passed)
        assert transport.flow_value == transport.total
        if w == 3:
            # Check the biregularity used to lift each nonzero orbit-to-orbit flow.
            incoming, out = Counter(), {}
            for i, src in enumerate(source.owner):
                degree = Counter(target.owner[i^(h//2)] for h in transport.allowed)
                for dest in transport.plan[src]:
                    pair = src, dest
                    assert out.setdefault(pair, degree[dest]) == degree[dest] > 0
                for h in transport.allowed:
                    j = i^(h//2)
                    if target.owner[j] in transport.plan[src]:
                        incoming[src, j] += 1
            for (src, j), degree in incoming.items():
                dest = target.owner[j]
                assert degree*target.sizes[dest] == out[src, dest]*source.sizes[src]
        clauses, model = native_model(w)
        for _ in range(24):
            y, x, full = transport.draw_native(model, rng)
            assert axis_distance(y, x) <= passed
            assert direct_loss(clauses, full) == 9*w + excess(x, 1)
        print("period, orbits, failed and attainable radii", w, len(source.roots),
              len(target.roots), failed, passed)


def axis_word(cols, sector):
    v = packed([column_defects(c, sector) for c in cols])
    h = packed([a^b for a, b in zip(cols, (*cols[1:], cols[0]))])
    return v | (h << (4*len(cols)))


def exchange_controls():
    rng = Random(231)
    all_masks = [axis_word(columns(i, 3), 1) for i in range(0, 1 << 12, 2)]
    for i, mask in enumerate(all_masks):
        got = minimum_disagreement_cycle(columns(2*i, 3))
        used = axis_word(got, 1)
        assert not used & ~mask
        assert used.bit_count() == min(m.bit_count() for m in all_masks if not m & ~mask)
    tested = 0
    for w in (3, 4, 8, 16, 24):
        for _ in range(70):
            y, x = (pinned(tuple(rng.randrange(16) for _ in range(w))) for _ in range(2))
            new_y, new_x = exchange(y, x)
            assert exchange(new_y, new_x) == (y, x)
            assert excess(new_y, 0)+excess(new_x, 1) == excess(y, 0)+excess(x, 1)
            assert axis_distance(y, new_x) <= 4*w+(w % 2)
            tested += 1
        if w % 8 == 0:
            fast = tuple(CYCLE[3*j % 8] for j in range(w))
            assert minimum_disagreement_cycle(fast) == fast
            assert axis_distance((0,)*w, fast) == 4*w
    print("exhaustive shortest disagreement cycles and replica exchanges", len(all_masks), tested)


def lower_radius():
    x = [CYCLE[3*j % 8] for j in range(8)]
    edges = []
    for j, y, z in product(range(8), range(16), range(16)):
        other = (j+1) % 8
        base = column_defects(y, 0).bit_count()+(y^z).bit_count()
        edit = column_defects(y^x[j], 1).bit_count()+(y^z^x[j]^x[other]).bit_count()
        edges.append((16*j+y, 16*other+z, 2*base+3*edit-12))
    potential = [0]*128
    for _ in range(128):
        old = potential[:]
        for i, j, cost in edges:
            potential[j] = min(potential[j], potential[i]+cost)
        if potential == old:
            break
    shifted = [(i, j, price+potential[i]-potential[j]) for i, j, price in edges]
    assert min(price for _, _, price in shifted) == 0
    top = max(price for _, _, price in shifted)
    den = 16**top
    def multiply(v):
        out = [0]*len(v)
        for i, j, price in shifted:
            out[i] += 16**(top-price)*v[j]
        return out
    vec = [1]*128
    for _ in range(8):
        vec = multiply(vec)
    assert all(3*p <= 8*den*q for p, q in zip(multiply(vec), vec))
    assert (F(8, 3)*(1+COLD)**4)**2 < 8
    print("fast-wall reduced arc costs and Perron vector entries", len(shifted), len(vec))


def intervals():
    rng = Random(341)
    count = 0
    for _ in range(4000):
        w = rng.randrange(3, 32)
        cost, gain = [[rng.randrange(7) for _ in range(w)] for _ in range(2)]
        total = sum(cost)
        budget = rng.randrange(total+1)
        got = best_interval(cost, gain, budget+12)
        assert sum(cost[i] for i in got) <= budget+12
        assert total*sum(gain[i] for i in got) >= budget*sum(gain)
        count += 1
    return count


def parent_controls():
    rng = Random(5552)
    checked = 0
    for w in (3, 4, 16, 32, 64, 128):
        records = ([columns(i, w) for i in range(0, 1 << (4*w), 2)] if w <= 4
                   else [pinned(tuple(rng.randrange(16) for _ in range(w))) for _ in range(300)])
        for period in ((0, 15), CYCLE, tuple(CYCLE[3*j%8] for j in range(8)), (1, 13, 8, 3)):
            records.append(pinned(tuple(period[i % len(period)] for i in range(w))))
        for z in records:
            for sector in range(2):
                old = excess(z, sector)
                if 2*old <= w:
                    continue
                parent = lower_parent(z, sector)
                assert 60*(old-excess(parent, 1-sector)) >= w
                assert 90*(axis_distance(z, parent)-41) <= 181*w
                checked += 1
    print("energy-lowering parents and cyclic mass intervals", checked, intervals())


def residual_controls():
    # Replay the abstract residual recursion on every atom using one common capacity scale.
    w = 3
    words = [columns(k, w) for k in range(0, 1 << (4*w), 2)]
    energies = [[excess(z, s) for z in words] for s in range(2)]
    weights = [[1 << (256*(20-e)) for e in row] for row in energies]
    totals = list(map(sum, weights))
    mass = [[v*totals[1-s] for v in row] for s, row in enumerate(weights)]
    remaining = [row[:] for row in mass]
    for e, s, i in sorted(((e, s, i) for s, row in enumerate(energies)
                           for i, e in enumerate(row) if 2*e > w), reverse=True):
        j = packed(lower_parent(words[i], s))//2
        assert energies[1-s][j] < e
        amount = remaining[s][i]
        assert 0 < amount <= mass[s][i]
        remaining[1-s][j] -= amount
        remaining[s][i] = 0
    assert sum(remaining[0]) == sum(remaining[1]) > 0
    assert all(v >= 0 for row in remaining for v in row)
    rng = Random(9185)
    for w in (4, 16, 24, 64):
        editor = NearDoubleWidthEditor(w)
        clauses, model = native_model(w)
        for _ in range(12):
            y, x, full = editor.draw_native(model, rng)
            assert 90*(axis_distance(y, x)-41) <= 181*w
            assert direct_loss(clauses, full) == 9*w+excess(x, 1)
    # Exercise the tiny incoming branch with its exact integer acceptance interval.
    class Tape:
        def __init__(self, candidates):
            self.candidates = iter(candidates)
        def getrandbits(self, _):
            return next(self.candidates)
        def randrange(self, _):
            return 0
    w = 16
    editor = NearDoubleWidthEditor(w)
    candidate = tuple(CYCLE[3*j%8] for j in range(w))
    parent = lower_parent(candidate, 1)
    assert editor.incoming(parent, 0, Tape([packed(candidate)//2, 0])) == candidate
    print("exact residual atom capacities and microscopic lifts", 2*len(words), 48)


if __name__ == "__main__":
    finite()
    exchange_controls()
    lower_radius()
    parent_controls()
    residual_controls()
