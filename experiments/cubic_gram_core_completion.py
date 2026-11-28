"""Check the physical core comparison and monochromatic stars on cubic NAE contacts."""

from bisect import bisect_right
from collections import Counter
from fractions import Fraction as F
from itertools import accumulate, product
from math import comb
from random import Random

from gram_selected_nae_pairs import motif, ordinary_fail
from hyperplanes_on_cubic_nae_contacts import perfect_matchings, petersen, repeated_edges, source
from interior_selector_marginal import A, W, mul, private, trace_chain
from physical_cycle_histogram_scores import raw_bridge
from physical_cycle_wall_locations import packet


def native_pair_controls():
    rows = motif()
    checked = 0
    for edge, (x, y, z) in enumerate(rows[:3]):
        packet_rows = [rows[edge], *[r for r in rows[3:] if r[1] == -z]]
        sites = [z, *[r[2] for r in packet_rows[1:]]]
        for vx, vy in product(range(2), repeat=2):
            histogram = Counter()
            for values in product(range(2), repeat=7):
                raw = (vx << (x-1)) | (vy << (y-1))
                raw |= sum(value << (site-1) for value, site in zip(values, sites))
                histogram[sum(ordinary_fail(row, raw) for row in packet_rows)] += 1
                checked += 1
            if vx == vy:
                predicted = Counter({i: comb(6, i) for i in range(7)})
                predicted[1] += 64
            else:
                predicted = Counter({i: 16*comb(3, i) for i in range(4)})
            assert histogram == predicted
    return checked


def literal_gate_controls():
    """Sum true ternary traces after permuting individually labeled copies of a signed row."""
    rng = Random(937)
    count = 0
    for spacer, repeats in ((2, 1), (2, 2), (4, 2)):
        letters = [mul(private(c), raw_bridge(spacer)) for c in (0, 1)]
        probe = mul(private(1, probe=True), raw_bridge(spacer, 1))
        rho = F(W**spacer+2, W**spacer-1)
        lam = F(15*A+3, 15*A+5)**repeats
        q = lam*rho**(2*repeats)
        assert q < 1
        for trial in range(4):
            slots = [j for j in range(10) for _ in range(repeats)]
            slots.extend((-3, -2, -1))
            rng.shuffle(slots)

            def literal(controls):
                fixed = {-3: letters[0], -2: letters[trial % 2], -1: probe}
                return trace_chain([fixed[j] if j < 0 else letters[controls[j]] for j in slots])

            ref = literal((1,)*10)
            for values in product(range(2), repeat=3):
                # The two ORs of a signed NAE row can have different trailing positions.
                opposite = tuple(1-v for v in values[1:]+values[:1])
                fail = int(len(set(values)) == 1)
                weight = 0
                for s, t in product(range(2), repeat=2):
                    truth = packet(1, s, values[0], any(values[1:]))
                    truth += packet(1, t, opposite[0], any(opposite[1:]))
                    violations = 10-sum(truth)
                    part = literal(truth)
                    assert (lam/rho**(2*repeats))**violations <= F(part, ref) <= q**violations
                    weight += part
                    count += 1
                assert F(weight, ref) <= (1+q)**2*(2*q)**fail
                if not fail:
                    assert weight >= ref
    return count


def star_masks(stars):
    return [sum(1 << (e-1) for e in star) for star in stars]


def mono(raw, mask):
    return (raw & mask) in (0, mask)


def core_histogram(edges):
    _, stars = source(edges)
    masks = star_masks(stars)
    return Counter(sum(mono(raw, mask) for mask in masks) for raw in range(1 << len(edges)))


def graph_controls():
    graphs = [[(0, 1)]*3, [(i, j) for i in range(4) for j in range(i+1, 4)],
              [(i, j+3) for i, j in product(range(3), repeat=2)], petersen()]
    count = 0
    for edges in graphs:
        _, stars = source(edges)
        masks = star_masks(stars)
        k = len(stars)
        counts = core_histogram(edges)
        assert 4*sum(m*v for m, v in counts.items()) == k*(1 << len(edges))
        assert counts[0]**3 >= 2**(2*k)
        for matching in perfect_matchings(stars):
            assert all(len(set(star) & matching) == 1 for star in stars)
        floor = F(1, 1+3*256**4)
        # Fix the complement of a star, then enumerate its eight exact ideal core masses.
        for mask in masks:
            exterior = 0
            while True:
                obs, total, part = 0, 0, mask
                while True:
                    raw = exterior | part
                    mass = 256**(k-sum(mono(raw, a) for a in masks))
                    total += mass
                    if mono(raw, mask):
                        obs += mass
                    if part == 0:
                        break
                    part = (part-1) & mask
                assert F(obs, total) >= floor
                count += 1
                outer = ((1 << len(edges))-1) ^ mask
                if exterior == outer:
                    break
                exterior = (exterior-outer) & outer
    return count


def cut_types(edges):
    """Cut edge zero. Fix the incoming bit to zero and enumerate both outgoing bits."""
    outgoing, incoming = edges[0]
    _, stars = source(edges)
    masks = star_masks([[e-1 for e in row if e != 1] for row in stars])
    tables = [[], []]
    for value in (0, 1):
        for raw in range(1 << (len(edges)-1)):
            m = 0
            for v, mask in enumerate(masks):
                if v in (incoming, outgoing):
                    fixed = 0 if v == incoming else value
                    m += (raw & mask) == (mask if fixed else 0)
                else:
                    m += mono(raw, mask)
            tables[value].append(m)
    return tables


def cut_polynomials(edges):
    return [Counter(row) for row in cut_types(edges)]


def polynomial(table, z):
    return sum(coef*z**j for j, coef in table.items())


def transfer_controls():
    petersen_edges = petersen()
    same, different = cut_polynomials(petersen_edges)
    assert core_histogram(petersen_edges) == Counter({i: 2*v for i, v in same.items()})
    assert [same[j] for j in range(11)] == [891,3160,4605,3960,2470,1032,210,40,15,0,1]
    assert [different[j] for j in range(11)] == [910,3114,4592,4064,2428,964,256,48,6,2,0]
    tau = F(1, 256)
    combined = same+different
    mass = polynomial(combined, tau)
    assert abs(polynomial(same, tau)-polynomial(different, tau)) < mass/2
    limiting_mean = sum(j*v*tau**j for j, v in combined.items())/(10*mass)
    assert F(13, 10000) < limiting_mean < F(15, 10000)
    for tilt, numerator in ((F(31, 32), 13), (F(33, 32), 15)):
        ratio = polynomial(combined, tilt*tau)/mass
        assert ratio**1000 <= tilt**numerator * F(99999, 100000)**1000
    # Close the cut on smaller cyclic contacts and compare the complete type polynomial.
    checks = 0
    for base, copies in (([(0, 1)]*3, 4), ([(0, 1)]*3, 5), (petersen_edges, 1)):
        d, o = cut_polynomials(base)
        edges, _ = repeated_edges(base, copies)
        hist = core_histogram(edges)
        m = copies*(1+max(max(e) for e in base))
        for z in range(m+1):
            dd, oo = polynomial(d, z), polynomial(o, z)
            assert polynomial(hist, z) == (dd+oo)**copies+(dd-oo)**copies
            checks += 1
    return limiting_mean, checks


def ideal_ring_draw(edges, copies, rng):
    """Sample the perfect-filling core marginal and return its exact normalized atom."""
    types = cut_types(edges)
    k = 1+max(max(e) for e in edges)
    cumulative = [list(accumulate(256**(k-m) for m in row)) for row in types]
    same, different = (row[-1] for row in cumulative)

    def entry(distance, mismatch):
        total = (same+different)**distance
        gap = (same-different)**distance
        return (total-gap if mismatch else total+gap)//2

    initial = rng.randrange(2)
    incoming, raw, exponent = initial, 0, 0
    mask = (1 << (len(edges)-1))-1
    for j in range(copies):
        left = copies-j-1
        weights = [(different if incoming != b else same)*entry(left, b != initial)
                   for b in (0, 1)]
        outgoing = int(rng.randrange(sum(weights)) >= weights[0])
        b = incoming ^ outgoing
        ix = bisect_right(cumulative[b], rng.randrange(cumulative[b][-1]))
        exponent += k-types[b][ix]
        inside = ix ^ (mask if incoming else 0)
        raw |= (outgoing | (inside << 1)) << (j*len(edges))
        incoming = outgoing
    assert incoming == initial
    return raw, F(256**exponent, 2*entry(copies, 0))


def draw_controls():
    rng = Random(9871)
    count = 0
    for base, copies, draws in (([(0, 1)]*3, 4, 64), (petersen(), 3, 4)):
        edges, _ = repeated_edges(base, copies)
        _, stars = source(edges)
        masks = star_masks(stars)
        k = len(stars)
        a, b = cut_polynomials(base)
        same, different = (polynomial(tab, F(1, 256)) for tab in (a, b))
        z = (same+different)**copies+(same-different)**copies
        for _ in range(draws):
            raw, atom = ideal_ring_draw(base, copies, rng)
            m = sum(mono(raw, mask) for mask in masks)
            assert raw < 1 << len(edges) and 0 <= m <= k
            assert atom == F(1, 256**m)/z
            count += 1
    return count


def constants():
    lucas = [2, 1]
    for n in range(2, 101):
        lucas.append(sum(lucas[-2:]))
        assert lucas[n]**3 >= 2**(2*n)
    floor, distortion = F(1, 1+3*256**4), F(1100, 2**96)
    assert floor/8 > F(1, 2**37) and floor/32-distortion > F(1, 2**40)
    assert distortion < F(1, 2**85)
    assert F(3, 5)**64 * 2**10 < F(1, 2**36)
    # The read-two Chernoff bound has strictly positive exponential rate.
    assert F(1, 2)*F(7, 6)**7 > 1


if __name__ == '__main__':
    constants()
    print(f'Checked {native_pair_controls()} private native words and {literal_gate_controls()} literal thermal traces.')
    print(f'Verified {graph_controls():,} fully conditioned ideal star tables on four cubic contacts.')
    mean, checks = transfer_controls()
    print(f'Petersen-ring ideal limiting monochromatic fraction {float(mean):.12f}.')
    print(f'Checked both rational physical tail certificates and {checks} cyclic transfer evaluations.')
    print(f'Checked {draw_controls()} exact ideal draws against their complete core atoms.')
