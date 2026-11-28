"""Replay the distributed cut, the local repair, and the printed two-matching reduction."""

from fractions import Fraction as F
from itertools import product
from random import Random

from bounded_cycles_for_a_sat_bit import (ANCHOR_REWARDS, CONTROLS, EQUALITY_REWARDS, DistributedCut,
                                        DistributedCycles, PrintedXorRing, RepeatedCutOrder,
                                        certified_rounds, cycle_multiplier, error_rates)
from crossed_control_rows_on_the_xor_path import WorkPermutation
from flat_weight_binary_path import accepts
from sampler_cut_mixtures import mgg_edges
from sampling_bounded_opposition_cycles import matching_cycles, rate_bounds


BITS = (0, 1)


def mark_permutations():
    checks = 0
    for c, k in product((2, 3, 4), (1, 2, 5)):
        for a in (k*c, k*c+1):
            work = (6*c+3)*a
            layout = WorkPermutation(6, c, 3, a, work+5, [(0, 3), (1, 2)], [5], rounds=k)
            for crossed in BITS:
                ids = [layout.original(i, crossed) for i in range(layout.total)]
                assert sorted(ids) == list(range(layout.total))
                assert all(layout.position(v, crossed) == i for i, v in enumerate(ids))
                checks += len(ids)
            # Read the actual distinct-control repeat indices in every crossing round.
            for turn, i, j in product(range(k), range(c), range(c)):
                pos = 4*((turn*c+i)*c+j)
                assert layout.original(pos) == i*a+turn*c+j
                assert layout.original(pos+1) == (3*c+j)*a+turn*c+i
    return checks


def local_clause_tables():
    checked = repairs = 0
    for signs in product((-1, 1), repeat=3):
        row = tuple((i+1)*s for i, s in enumerate(signs))
        cut = DistributedCut([row], 1, 1)
        for old in product(BITS, repeat=3):
            for y, f in product(BITS, repeat=2):
                optimum = cut.completion(old, [y], [f])
                failure = int(not any(old[abs(l)-1] ^ f ^ (l < 0) for l in row))
                expected = 8+(y^f)*(1-2*failure)
                assert cut.score(optimum) == expected
                for triple in product(BITS, repeat=3):
                    bits = list(optimum)
                    for v, bit in zip(cut.helpers[0], triple):
                        bits[v] = bit
                    assert cut.score(bits) <= expected
                    checked += 1
                    if f:
                        corrected = bits.copy()
                        corrected[cut.anchors[0]] = 0
                        for gamma in (F(1, 2), F(1), F(2)):
                            assert cut.potential(corrected, gamma)-cut.potential(bits, gamma) >= gamma
                            repairs += 1
    return checked, repairs


def switch_components():
    words = repairs = 0
    for side in (2, 3, 4):
        q = side*side
        graph = mgg_edges(side)
        adjacent = [0]*q
        for u, v in graph:
            adjacent[u] |= 1 << v
            adjacent[v] |= 1 << u
        assert all(x.bit_count() <= 8 for x in adjacent)
        for mask in range(1 << q):
            ones = mask.bit_count()
            majority = int(2*ones > q)
            minority = mask ^ (((1 << q)-1) if majority else 0)
            t = minority.bit_count()
            boundary = sum(((mask >> u) ^ (mask >> v)) & 1 for u, v in graph)
            assert 5*boundary >= 2*t
            assert EQUALITY_REWARDS*boundary-3*t >= 5*t
            if minority & 1:
                component, frontier = 0, 1
                while frontier:
                    u = (frontier & -frontier).bit_length()-1
                    component |= 1 << u
                    frontier |= adjacent[u] & minority
                    frontier &= ~component
                size = component.bit_count()
                repaired = mask ^ component
                after = sum(((repaired >> u) ^ (repaired >> v)) & 1 for u, v in graph)
                assert size <= q//2 and EQUALITY_REWARDS*(boundary-after)-3*size >= 5*size
                assert (repaired ^ component) == mask
                repairs += 1
            words += 1
    return words, repairs


def coded_words(rng):
    yes = [(1, 2, 3)]*8
    no = [tuple((j+1)*s for j, s in enumerate(signs)) for signs in product((-1, 1), repeat=3)]
    codes = [DistributedCycles(DistributedCut(source, F(1, 8), 8), 2) for source in (yes, no)]
    c0, c1 = codes
    assert c0.layers == c1.layers and c0.pairs != c1.pairs and c0.unary == c1.unary
    assert c0.fixed_physical_order()[1:3] == c1.fixed_physical_order()[1:3]
    assert c0.fixed_physical_order()[-1] != c1.fixed_physical_order()[-1]
    tests = labels = 0
    for code, yes_input in zip(codes, (True, False)):
        cut, r = code.cut, code.replication
        first, _, last = code.layers
        _, _, masks = matching_cycles(code.width, [p for p, _ in first], [p for p, _ in last])
        assert len(masks) == cut.variables and 2*max(m.bit_count() for m in masks) <= cycle_multiplier(8)*r
        # Unanimous local switch optimizes the guarded truth table on both promises.
        for y in BITS:
            best = max(cut.score(cut.completion(old, [y]*cut.q, [0]*cut.m))
                       for old in product(BITS, repeat=3))
            assert best == EQUALITY_REWARDS*len(cut.graph)+8*cut.m+y*(1 if yes_input else -1)
        for _ in range(48):
            bits = [0]+[rng.randrange(2) for _ in range(cut.variables)]
            word = code.word(bits)
            assert accepts(first, word) and all(word[i] != word[j] for (i, j), _ in last)
            assert word[0] == bits[cut.switches[0]] and sum(word)*2 == code.width
            # Take integer v(0)=2, v(1)=3 so gamma=1, and remove every constant coefficient.
            native = sum((2+word[a])*(2+word[b]) for a, b in code.pairs)
            native += sum(2+word[a] for a in code.unary)
            assert native == r*(12*len(cut.edges)+2*ANCHOR_REWARDS*cut.m+cut.potential(bits, 1))
            tests += 1
        ring = PrintedXorRing(code.width, 200000, 190)
        k = ring.repeats//CONTROLS
        for fixed in BITS:
            ps, us = code.fixed_physical_order()[1:3] if fixed else (code.pairs, code.unary)
            full = ring.layout(ps, us, rounds=k)
            succinct = RepeatedCutOrder(code, ring, fixed, rounds=k)
            ends = (0, 2*succinct.pair_work, 2*succinct.cross_work, 2*ring.work, ring.total)
            for lo, hi in zip(ends, ends[1:]):
                for pos in [lo, hi-1, *(rng.randrange(lo, hi) for _ in range(200))]:
                    original = succinct.original(pos)
                    assert full.original(pos) == original and full.position(original) == pos and ring.row(original)
                    labels += 1
    return tests, labels, cut.variables, code.width


def original_strengths(rng):
    a, j, degree, h, alpha = 200000, 190, 8, 7, F(1, 8)
    k = a//CONTROLS
    eta, zeta, ge, le = error_rates(a, j, j)
    _, delta = rate_bounds(a, j, j)
    r = certified_rounds(degree, alpha, a, j, j, h)
    cap = cycle_multiplier(degree)
    assert 11*cap*ge <= eta*alpha/32 and cap*le <= eta/4
    assert eta*r >= 128*(1+h)/alpha
    # The root-component probability is at most 6*2^(-eta R) when eta R >= 8.
    assert eta*r >= h+4
    yes, no = [], []
    for block in range(8):
        no.extend(tuple((3*block+i+1)*s for i, s in enumerate(signs)) for signs in product((-1, 1), repeat=3))
        yes.extend([(3*block+1, 3*block+2, 3*block+3)]*8)
    codes = [DistributedCycles(DistributedCut(rows, alpha, degree), r) for rows in (yes, no)]
    ring = PrintedXorRing(codes[0].width, a, j)
    assert codes[0].sizes == codes[1].sizes and 2*max(codes[0].sizes) <= cap*r
    m = len(yes)
    assert codes[0].cut.variables <= 11*m and ring.sites <= 11*m*cap*r
    global_log_gap = eta*r*alpha*m/4-ge*ring.sites-1-codes[0].cut.variables
    assert global_log_gap > h+1
    # Bounds for all private orders and the SAT witness at the same physical strengths.
    lower = int((1-4*zeta)*(h-2)*F(2, 3)/delta)
    easy = int((F(1, 8)-zeta)/(2*delta))
    assert 0 < easy < lower < 2*max(codes[0].sizes)
    checked = 0
    for fixed in BITS:
        orders = [RepeatedCutOrder(code, ring, fixed, rounds=k) for code in codes]
        regions = ((0, 2*orders[0].pair_work), (2*orders[0].pair_work, 2*orders[0].cross_work),
                   (2*orders[0].cross_work, 2*ring.work), (2*ring.work, ring.total))
        term = next(t for t, (u, v) in enumerate(zip(codes[0].term_ports, codes[1].term_ports)) if u != v)
        first_macro = 8*term*r*k*CONTROLS**2
        different = False
        for pos in (first_macro, first_macro+1):
            left, right = (order.original(pos) for order in orders)
            assert ring.row(left) and ring.row(right)
            different |= left != right
            checked += 1
        for lo, hi in regions:
            for pos in [lo, hi-1, *(rng.randrange(lo, hi) for _ in range(10))]:
                left, right = (order.original(pos) for order in orders)
                assert all(ring.row(t) for t in (left, right))
                different |= left != right
                checked += 1
        assert different == (not fixed)
    return (k, easy.bit_length(), lower.bit_length(), (2*max(codes[0].sizes)).bit_length(),
            ring.total.bit_length(), int(global_log_gap), checked)


if __name__ == "__main__":
    rng = Random(702421)
    print("complete small row permutations", mark_permutations(), flush=True)
    print("literal guarded assignments and anchor repairs", local_clause_tables(), flush=True)
    print("switch cuts and rooted minority repairs", switch_components(), flush=True)
    print("printed orientation scores, row comparisons, free cycle bits and path sites", coded_words(rng), flush=True)
    print("crossing rounds, easy/necessary/witness cycle-length bits, inventory bits, majority log gap, row queries",
          original_strengths(rng), flush=True)
