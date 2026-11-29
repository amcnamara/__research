"""Original-strength conditional odds, shared histories, high-width counts and literal draws."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import prod
from random import Random

from check_affine_xor_path_evidence import direct_loss
from check_paired_winding_at_native_junctions import integer_h
from check_sat_loss_at_five_row_junctions import print_native
from check_winding_at_signed_five_row_junctions import conditional_atom
from native_heat_bath_with_unbounded_source_degree import (
    BITS, COLD, MOMENT_PAIRS, QUEUE_WEIGHT, TIME_WEIGHT, TRIPLES, NativeSourceHeatBath, thermal_table,
)
from sampler_local_views import mgg_edges


def signed_row(scope, corner):
    return tuple(-j if b else j for j, b in zip(scope, corner))


def bounds():
    a, b = QUEUE_WEIGHT, TIME_WEIGHT
    base = F(15, 7)
    assert 2/(1+base) == F(7, 11) < 4/(1+base**2) == F(98, 137)
    assert base**2*(2*(base-1)-1) > 1
    assert all(b*(1+(a**(2*r)-1)/(1+base**r)) < a for r in (1, 2))
    assert base > 2*a*a and b*(1+F(3,4)*(a-1)/a) < a
    assert base**255 > 2**256 * F(17, 16)**256
    assert a*a < F(17, 16) and b*(1+(a*a*F(16,17))**256) < a
    sharp = []
    for dec in BITS:
        h = thermal_table(dec)
        ratios = [y/x for x, y in zip(h, h[1:])]
        low, high = min(ratios), max(ratios)
        assert low > base and high <= 2**256
        def star(r):
            return 2*r * (1/(1+low**r)-1/(1+high**r))
        r = 1 if dec else 2
        if dec:
            assert low > F(13, 5) and star(1) > 4/(1+F(13,5)**2)
        else:
            assert star(2) > max(star(1), 6/(1+base**3))
        rows = [(1, 2*j+2, 2*j+3) for j in range(r)]
        law = NativeSourceHeatBath(rows, dec)
        update = law.updates[0]
        assert len(update.neighbors)*(update.high-update.low) == star(r)
        sharp.append((r, round(float(star(r)), 10)))
    return sharp


def small_controls(rng):
    entries = intervals = atoms = counts = pins_checked = 0
    neutral = [signed_row((1, 2, 3), x) for x in TRIPLES]
    examples = [
        ([(1, -2, 3), (1, -2, 4), (1, 3, 4)], {2: 1}),
        ([(1, -2, 3)]*5, {}),
        (neutral + [(2, -3, 4)]*4, {4: 0}),
        (neutral*2, {1: 0, 2: 1, 3: 0}),
    ]
    for dec, (rows, pins) in product(BITS, examples):
        law = NativeSourceHeatBath(rows, dec, pins)
        assert law.mean_reads() <= F(98, 137) and law.counting_certificate()
        hs = thermal_table(dec)
        raw = {}
        for bits in product(BITS, repeat=len(law.names)):
            word = dict(zip(law.names, bits))
            w = (1 << (len(rows)+1)) * prod(hs[sum(word[abs(lit)] ^ (lit < 0) for lit in row)]
                                              for row in rows)
            if any(word[j] != bit for j, bit in pins.items()):
                assert law.source_mass(word) == 0
                continue
            assert law.source_mass(word) == w
            raw[bits] = w
        total = sum(raw.values())
        for i, v in enumerate(law.names):
            if v in pins:
                continue
            update = law.updates[i]
            marg = sum(w for x, w in raw.items() if x[i])/total
            for bits in raw:
                zero, one = (bits[:i]+(b,)+bits[i+1:] for b in BITS)
                p = raw[one]/(raw[zero]+raw[one])
                parents = tuple(bits[j] for j in update.neighbors)
                assert update.one(parents) == p and update.low <= p <= update.high
                if update.high > update.low:
                    assert update.low+(update.high-update.low)*update.ambiguous_one(parents) == p
                entries += 1
            for cap in (1, 3, 5):
                a, b = law.marginal_interval(v, cap)
                assert a <= marg <= b
                intervals += 1
        for _ in range(2):
            full = law.sample_exact(rng)
            assert all(full[v] == b for v, b in pins.items())
            conditional_atom(rows, {v: full[v] for v in law.names}, full, dec, COLD)
            atoms += 1
        for eps in (F(1,2), F(1,4)):
            lo, hi = law.partition_interval(eps)
            assert lo <= total <= hi <= (1+eps)*lo
            counts += 1
        for v in law.names:
            if v not in pins:
                child = law.with_pins({v: 0})
                assert child.counting_certificate() and child.mean_reads() <= law.mean_reads()
                pins_checked += 1
    return entries, intervals, counts, atoms, pins_checked


def expander_controls(rng):
    side, copies = 4, 4
    n = side**2
    edges = sorted({tuple(sorted(edge)) for edge in mgg_edges(side)})
    rows = [(u+1, v+1, n+e+1) for e, (u, v) in enumerate(edges) for _ in range(copies)]
    switch = {v for v in range(1, n+len(edges)+1) if rng.randrange(2)}
    rows = [tuple(-v if v in switch else v for v in rng.sample(row, 3)) for row in rng.sample(rows,len(rows))]
    # Enumerate only payload words in the independent check. Each private flag
    # sums to a pair factor. The pair histogram groups equal integer monomials.
    histogram = Counter()
    for word in range(1 << n):
        levels = Counter(((word >> u) & 1)+((word >> v) & 1) for u, v in edges)
        histogram[tuple(levels[j] for j in range(3))] += 1
    cases = []
    for dec in BITS:
        law = NativeSourceHeatBath(rows, dec)
        h = integer_h(dec)
        pair = [h[j]**copies+h[j+1]**copies for j in range(3)]
        scalar = (thermal_table(dec)[0]/h[0])**len(rows) * (1 << (len(rows)+1))
        direct = scalar * sum(count*prod(x**k for x,k in zip(pair,key)) for key,count in histogram.items())
        lo, hi = law.partition_interval(F(1,2))
        assert lo <= direct <= hi <= F(3,2)*lo
        full = law.sample_exact(rng)
        _, last, blocks = print_native(rows, dec)
        assert set(full) == set(range(1,last+1))
        assert sum(direct_loss(block,full) for block in blocks) >= direct_loss(rows,full)
        assert 32*direct_loss(rows,full) < 3*len(rows)
        cases.append((len(law.names), last, round(float(hi/lo), 8)))
    return len(edges), len(histogram), 1 << n, cases


def neutral_promise_controls(rng):
    n = 9
    edges = sorted({tuple(sorted((i, (i+d) % n))) for i in range(n) for d in range(1, 5)})
    sizes = []
    for dec, far in product(BITS, repeat=2):
        corners = TRIPLES if far else tuple(x for x in TRIPLES if x[2])*2
        rows = [signed_row((u+1,v+1,n+i+1), x) for i,(u,v) in enumerate(edges) for x in corners]
        pins = {1: 1, n+1: int(not far)}
        law = NativeSourceHeatBath(rows, dec, pins)
        assert law.mean_reads() == 0 and law.counting_certificate()
        h0,h1,h2,h3 = thermal_table(dec)
        flag = ((h0*h1**3*h2**3*h3,)*2 if far
                else ((h1*h2**2*h3)**2, (h0*h1**2*h2)**2))
        expected = (1 << (len(rows)+1+n-1))*flag[pins[n+1]]*sum(flag)**(len(edges)-1)
        lo, hi = law.partition_interval(F(1,4))
        assert lo <= expected <= hi <= F(5,4)*lo
        full = law.sample_exact(rng)
        assert all(full[v] == b for v,b in pins.items())
        assert direct_loss(rows,full) == (len(edges) if far else 2*sum(full[n+1+j] for j in range(len(edges))))
        sizes.append(len(full))
    return n, len(edges), sizes


def mixed_and_large_degree(rng):
    checks = []
    for dec in BITS:
        parity = [signed_row((1,2,3), x) for x in TRIPLES if sum(x) % 2 == 0]
        bad = NativeSourceHeatBath(parity, dec)
        assert bad.mean_reads() > 2-F(1,2**200) and not bad.counting_certificate()
        update = bad.updates[0]
        values = [update.one(x) for x in product(BITS, repeat=2)]
        assert values == [update.high, update.low, update.low, update.high]
        try:
            bad.sample_sources(rng)
        except ValueError as ex:
            assert 'reads' in str(ex)
        else:
            raise AssertionError("an uncertified parity read was accepted")
        # Each of the 512 leaves is used once. The center has 255 positive
        # and one negative occurrence. No complete neighborhood table fits.
        rows = [(1 if j else -1, 2*j+2, 2*j+3) for j in range(256)]
        law = NativeSourceHeatBath(rows, dec)
        head = law.updates[0]
        assert len(head.neighbors) == 512 and head.low > 1-F(1,2**22)
        assert law.counting_certificate() and law.mean_reads() < 1
        lo, hi = law.marginal_interval(1, 1)
        assert (lo, hi) == (head.low, head.high)
        checks.append((len(head.neighbors), len(law.sample_sources(rng))))
    return checks


def sharp_reciprocal_densities():
    a, b = MOMENT_PAIRS[1]
    base = F(15, 7)
    assert all(b*(1+(a**(2*r)-1)/(1+base**r)) < a for r in (1, 2))
    assert base > 2*a*a and b*(1+F(3,4)*(a-1)/a) < a
    results = []
    for dec, d in ((0, 237), (1, 187)):
        hs = thermal_table(dec)
        ratios = [v/u for u, v in zip(hs, hs[1:])]
        low, high = min(ratios), max(ratios)
        C = low**(d-1)/high
        beta = a**(2*d)/C
        assert beta < F(1,2) and a*a/low < F(1,2)
        assert b*(1+2*d*beta*(a-1)/a) < a
        means = []
        for r in (d-1, d):
            rows = [(1 if j else -1, 2*j+2, 2*j+3) for j in range(r)]
            law = NativeSourceHeatBath(rows, dec)
            head = law.updates[0]
            least, greatest = low**(r-1)/high, high**(r-1)/low
            assert head.low == least/(1+least) and head.high == greatest/(1+greatest)
            mean = 2*r*(head.high-head.low)
            assert (mean < 1) == (r == d)
            assert law.counting_certificate() == (r == d)
            means.append(round(float(mean), 8))
        results.append((dec, d, *means))
    return results


if __name__ == "__main__":
    rng = Random(24493)
    print("maximizing disjoint star occurrence and sharp full-neighborhood read mean", bounds(), flush=True)
    print("literal odds, time-history intervals, counts, microscopic atoms and pin tests",
          small_controls(rng), flush=True)
    print("expander edges, histogram classes, direct payload words, source/full names and count ratio",
          expander_controls(rng), flush=True)
    print("neutral promise payload, edges and pinned physical draws", neutral_promise_controls(rng), flush=True)
    print("mixed 512-neighbor centers and complete source sizes", mixed_and_large_degree(rng), flush=True)
    print("sharp reciprocal minority fractions, previous and successful center means",
          sharp_reciprocal_densities(), flush=True)
