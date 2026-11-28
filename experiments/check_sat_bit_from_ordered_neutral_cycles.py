"""Test guarded cut optima, fixed cycle sectors and both row-order-only encodings."""

from fractions import Fraction as F
from itertools import product
from math import comb
from random import Random

from crossed_control_rows_on_the_xor_path import CONTROLS, GAIN, PrintedXorRing, chart_remainder
from flat_weight_binary_path import accepts
from sampler_cut_mixtures import mgg_edges
from sat_bit_from_ordered_neutral_cycles import GuardedCut, NeutralCutCycles, RepeatedCutOrder, certified_replication
from sparse_middle_matching import MiddleMatching


BITS = (0, 1)


def old_loss(source, old):
    return sum(not any(old[abs(l)-1] ^ (l < 0) for l in row) for row in source)


def guarded_tables():
    checks = tested = 0
    for signs in product((-1, 1), repeat=3):
        source = [tuple((j+1)*s for j, s in enumerate(signs))]
        cut = GuardedCut(source, 1, 1)
        code = NeutralCutCycles(cut)
        coherent = MiddleMatching(code.layers)
        assert coherent.counter({0: 1}).total == coherent.counter({0: 0}).total == 128
        rename, pairs, unary, last = code.fixed_physical_order()
        for absolute in product(BITS, repeat=cut.variables):
            bits = (0, *absolute)
            word = code.word(bits)
            remapped = [0]*code.width
            for i, j in rename.items():
                remapped[j] = word[i]
            assert all(accepts(layer, word) for layer in code.layers)
            assert accepts(code.layers[0], remapped) and accepts(last, remapped)
            assert all(remapped[a] != remapped[b] for (a, b), _ in last)
            assert len(set(a for pair in code.pairs for a in pair) | set(code.unary)) == 4*len(cut.edges)+1
            assert sum(word) == sum(remapped) == code.width//2
            for w, ps, us in ((word, code.pairs, code.unary), (remapped, pairs, unary)):
                low, high = F(2, 3), F(7, 4)
                v = low, high
                actual = sum(v[w[a]]*v[w[b]] for a, b in ps)+sum(v[w[e]] for e in us)
                expected = (2*low*high*len(cut.edges)+(high-low)**2*cut.score(bits)
                            +low+(high-low)*(1-bits[cut.anchor]))
                assert actual == expected
                checks += 1
        for old in product(BITS, repeat=3):
            for y, anchor in product(BITS, repeat=2):
                bits = cut.completion(old, y, anchor)
                desired = 8-2*y*old_loss(source, old)+y
                assert cut.score(bits) == desired
                for aux in product(BITS, repeat=3):
                    candidate = list(bits)
                    for v, z in zip(cut.helpers[0], aux):
                        candidate[v] = z
                    assert cut.score(candidate) <= desired
                    tested += 1
    return checks, tested


def equal_scopes():
    yes = [(1, 2, 3)]*8
    no = [tuple(s*(j+1) for j, s in enumerate(signs)) for signs in product((-1, 1), repeat=3)]
    codes = [NeutralCutCycles(GuardedCut(rows, F(1, 8), 8)) for rows in (yes, no)]
    fixed = [code.fixed_physical_order() for code in codes]
    assert codes[0].layers == codes[1].layers
    assert codes[0].pairs != codes[1].pairs and codes[0].unary == codes[1].unary
    assert fixed[0][1:3] == fixed[1][1:3] and fixed[0][-1] != fixed[1][-1]
    for n, (code, source) in enumerate(zip(codes, (yes, no))):
        m, r = code.cut.m, code.replication
        model = MiddleMatching(code.layers)
        assert model.boundary == 0 and model.unrestricted == 6*m+2
        assert model.counter({0: 0}).total == model.counter({0: 1}).total == 2**49
        assert code.width == ((38+12*8)*m+4)*r+36*m+12
        opt = []
        for y in BITS:
            best = []
            for old in product(BITS, repeat=3):
                for anchor in BITS:
                    bits = code.cut.completion(old, y, anchor)
                    assert code.cut.score(bits) == 8*m + y*(1-2*old_loss(source, old))
                    assert code.word(bits)[0] == y ^ anchor
                    best.append(code.cut.score(bits))
            opt.append(max(best))
        assert opt == ([64, 65] if not n else [64, 63])
    return codes, codes[0].width, 2**49


def indexed(rows, rng):
    physical = PrintedXorRing(rows.width, 200000, 190)
    count = 0
    for normal in BITS:
        if normal:
            _, pairs, unary, _ = rows.fixed_physical_order()
        else:
            pairs, unary = rows.pairs, rows.unary
        expanded = physical.layout(pairs, unary)
        succinct = RepeatedCutOrder(rows, physical, normal)
        positions = [0, 2*succinct.pair_work-1, 2*succinct.cross_work, 2*physical.work-1, physical.total-2]
        positions.extend(rng.randrange(physical.total) for _ in range(2000))
        for j in positions:
            original = succinct.original(j)
            assert original == expanded.original(j) and expanded.position(original) == j
            assert physical.row(original)
            count += 1
    for k in (1, 2, 4, 7, 15):
        ring = PrintedXorRing(k, 1, 1)
        assert [ring.edge(i) for i in range(ring.edge_count)] == mgg_edges(ring.side)
    return count, physical.total


def certified(codes, rng):
    alpha, a, j = F(1, 8), 200000, 190
    m, d = 8, 8
    r = certified_replication(m, d, alpha, a, j, j)
    large = [NeutralCutCycles(code.cut, r) for code in codes]
    ring = PrintedXorRing(large[0].width, a, j)
    theta, _, error = chart_remainder(a, j, j)
    gap = GAIN*theta*alpha*r*m/4
    assert gap - error*ring.sites - 1 - large[0].cut.variables > gap/2 >= 16*m*m
    checked = 0
    for normal in BITS:
        orders = [RepeatedCutOrder(code, ring, normal) for code in large]
        positions = [0, 2*orders[0].pair_work-1, 2*orders[0].cross_work+1, ring.total-2, ring.total-1]
        # Target separately the formula rows, the tail of a macro, the native equalities and the probe.
        positions += [rng.randrange(2*orders[0].pair_work) for _ in range(24)]
        positions += [rng.randrange(2*orders[0].cross_work, 2*ring.work) for _ in range(8)]
        positions += [rng.randrange(2*ring.work, ring.total) for _ in range(24)]
        differences = 0
        for k in positions:
            o, p = [order.original(k) for order in orders]
            assert o in range(ring.total) and p in range(ring.total)
            assert all(all(v for v in ring.row(slot)) for slot in (o, p))
            differences += int(o != p)
            checked += 1
        if normal:
            assert differences == 0
        else:
            assert differences > 0
    return r.bit_length(), ring.total.bit_length(), int(gap/2), checked


def blind_reads():
    m = 10
    # Average the passing probability of a nonuniform, signing-independent readout.
    weights = [1+((x ^ (x >> 1)) % 13) for x in range(1 << m)]
    good = [sum(w for x, w in enumerate(weights) if (x^h).bit_count() < 2) for h in range(1 << m)]
    volume = 1+comb(m, 1)
    assert sum(good) == sum(weights)*volume
    assert min(good)*(1 << m) <= sum(weights)*volume
    return len(good), volume


if __name__ == "__main__":
    rng = Random(12732)
    print("signed rail scores and enumerated auxiliary settings", guarded_tables(), flush=True)
    codes, k, sector = equal_scopes()
    print("opposite promises on identical scopes, path sites and either sector count", 2, k, sector, flush=True)
    print("indexed row comparisons and original printed labels", indexed(codes[0], rng), flush=True)
    print("certified replication bits, row inventory bits, log-odds floor and queried labels",
          certified(codes, rng), flush=True)
    print("layout-blind hidden words and exact ball volume", blind_reads(), flush=True)
