"""Signed Walsh processing of the sparse hot state. Integer and dyadic controls."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import comb, factorial as fact
from random import Random

from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import transformed, literal_score
from dispersed_preparation_on_sparse_signed_star_profiles import trace_flips
from recovering_signed_five_row_paths import recover_printed_junctions
from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word

HOT = F(131071, 8589803521), F(1, 32768)
CUTS = (30000, 99714, 100065, 8032315, 624), (18000, 99860, 100032, 3938057, 150)


def constants():
    # 60 literal slots. Also check the tilt polynomial by independent convolution.
    stats = Counter({(0, 0, 0): 1})
    for j in range(30):
        step = Counter()
        for (x, y, k), c in stats.items():
            step[x, y, k] += c
            step[x, y, k+1] += 2*c
            step[x+(j < 15), y+(j >= 15), k+2] += c
        stats = step
    assert sum(stats.values()) == 1 << 60
    for d, Z, V, b, g in CUTS:
        z, v = F(Z, 100000), F(V, 100000)
        moment = sum(t*z**min(x, y)*v**(k-30) for (x, y, k), t in stats.items()) / (1 << 60)
        exact = sum(comb(15, i)*comb(15, j)*z**min(i, j)*v**(2*(i+j)-30)
                    *(1+2*v)**(30-i-j) for i, j in product(range(16), repeat=2)) / (1 << 60)
        A, B = 1-z, F(b, 10**9)
        assert moment == exact < 1-B
        low = (B+B**2/2+B**3/3-(F(45, 16)+F(60, d))*(A+A**2/2+A**3/(3*(1-A))))/60
        assert low > F(g, 10**10)
        print("edit denominator, moment upper, lower rate", d, float(1-B), float(low))

    # Tail and entropy for a single retained copy, m <= 1.05 N.
    c = F(1, 4*10**9)
    for u in HOT:
        # p=(1-sqrt(1-u^2))/2, use p < 1/65534^2
        pcap = F(1, 65534**2)
        assert u*u < 4*pcap*(1-pcap)
        assert (c-pcap)**2 > 2*c*F(1, 2*10**12)
    # log(4*10^9) <= 32 log(2) < 32*.694.
    assert sum(F(694, 1000)**j/fact(j) for j in range(7)) > 2
    assert F(105, 100)*c*(1+32*F(694, 1000)) < F(61, 10**10)
    assert 10*61+10 < 624 and 2*61+10 < 150


def bank(k, complete, single):
    # Signed sums for a Fourier character on complete pairs and single ends.
    table = {(0, 0): 1}
    for j in range(k):
        increment = (1, -2) if j < complete else (
            (-1, 0) if j < complete+single else (1, 2))
        nxt = Counter()
        for (zero, one), c in table.items():
            nxt[zero+1, one] += c
            nxt[zero, one+1] += c*increment[0]
            nxt[zero, one] += c*increment[1]
        table = {t: x for t, x in nxt.items() if x}
    return table


def orbit_table(k):
    return {(i, j): bank(k, i, j) for i in range(k+1) for j in range(k+1-i)}


def coefficients(k, stop):
    # Sum each bank's signed weights on the four rectangles defining the two minima.
    table = orbit_table(k)
    acc = {}
    for key, weights in table.items():
        acc[key] = {p: sum(c for (x, y), c in weights.items()
                           if min(x, p[0])+min(y, p[1]) <= stop)
                    for p in table[0, 0]}
    out = {}
    for a, f in table.items():
        for b, g in acc.items():
            out[a, b] = sum(x*g[p] for p, x in f.items())
    return out


def best_character():
    values = coefficients(15, 5)
    fair = values.pop(((0, 0), (0, 0)))
    unrotated = values[(15, 0), (15, 0)]
    peak = max(map(abs, values.values()))
    winners = [(a, b, x) for (a, b), x in values.items() if abs(x) == peak]
    print("fair, all-sites coefficient, maximizers, denominator", fair, unrotated,
          winners, 1 << 60)
    return fair, unrotated, winners



def transform(y):
    f = list(y)
    stride = 1
    while stride < len(y):
        for i in range(len(y)):
            if i & stride:
                u, v = f[i ^ stride], f[i]
                f[i ^ stride], f[i] = u+v, u-v
        stride *= 2
    return f


def small_circuit():
    # Direct Walsh census on a 2+2 version, before and after site dephasing.
    k = 2
    size = 1 << (4*k)
    mask = size-1

    def loss(x):
        counts = [[sum((x >> (2*(i+k*b))) & 3 == t for i in range(k)) for b in (0, 1)]
                  for t in (0, 3)]
        return sum(map(min, counts))

    accepted = [int(loss(w) == 0) for w in range(size)]
    coeff = coefficients(k, 0)
    for t, c in enumerate(transform(accepted)):
        def tp(n):
            a = [(t >> (2*(j+n*k))) & 3 for j in range(k)]
            return a.count(3), a.count(1)+a.count(2)
        assert c == coeff[tp(0), tp(1)]

    def gate(table, cz):
        out = [0]*size
        for i, a in enumerate(table):
            j = i ^ ((mask ^ 3) if i & 1 else 0)
            out[j] = -a if cz and j & 5 == 5 else a
        return out

    def through(row, cz):
        return transform(gate(transform(row), cz))

    for cz in (False, True):
        # A nonnegligible rational slope for testing interference.
        x = [7-(-1)**w.bit_count() for w in range(size)]
        source = sum(v*v for v in x)
        coherent = [F(v*v, size**2*source) for v in through(x, cz)]
        measured = [F(0)] * size
        for i in range(size):
            column = through([int(j == i) for j in range(size)], cz)
            for j, v in enumerate(column):
                measured[j] += F(v*v*x[i]**2, source*size**2)
        for i, (p, q) in enumerate(zip(coherent, measured)):
            assert p == (1-F(7, 25)*(-1)**(i & 3).bit_count())/size
            assert q == (F(1, size) if cz else p)
        print("two-row banks, CZ, coherent, dephased", cz,
              sum(a*b for a, b in zip(accepted, coherent)), sum(a*b for a, b in zip(accepted, measured)))

    for m in range(1, 10):
        x = Counter()
        for e in range(1 << m):
            bit = e.bit_count() & 1
            decoder, residual, flips = trace_flips([mask]*m, mask*bit, 7)
            assert decoder == bit and not residual and len(flips) == bit
            x[e ^ decoder, bit] += (-7)**(m-e.bit_count())  # overall sign immaterial
        cross = 2*sum(x[tag, 0]*x[tag, 1] for tag in range(1 << m))
        assert F(cross, 50**m) == -F(7, 25)


def numbered(decorated):
    # Complement-partner groups with the same pairs. The retained distance fails.
    rows = [(p if j < 15 else -p, s*(2*j+1), s*(2*j+2))
            for p in range(61, 125) for j in range(30) for s in [(-1)**p]]
    rng = Random(318400+decorated)
    flat = [r for packet in print_native(rows, decorated)[2] for r in packet]
    hidden = transformed(flat, rng)[0]
    old, kind, mapping = recover_printed_junctions(hidden)
    assert kind == decorated
    counts = Counter(abs(x) for row in old for x in row)
    pivots = sorted(x for x in counts if counts[x] == 30)
    assert len(pivots) == 64 and Counter(counts.values()) == {30: 64, 64: 60}
    banks = {p: [[], []] for p in pivots}
    for row in old:
        op, = [l for l in row if abs(l) in banks]
        a, b = sorted((l for l in row if l != op), key=abs)
        banks[abs(op)][int(op < 0)].append((a, b))
    base = [sorted(block) for block in banks[pivots[0]]]
    ordered = [l for block in base for pair in block for l in pair]
    assert len(set(map(abs, ordered))) == 60
    assert [len(k) for k in base] == [15, 15]
    signs = {}
    for p, blocks in banks.items():
        for s in (-1, 1):
            if sorted(sorted((a*s, b*s) for a, b in block) for block in blocks) == sorted(base):
                assert p not in signs
                signs[p] = s
    assert Counter(signs.values()) == {-1: 32, 1: 32}
    # In this frame each sparse target is one by the odd-row rule.
    assert trace_flips([(1 << 60)-1]*63, (1 << 60)-1, 56) == (1, 0, [0])

    def emit(word):
        raw = {abs(l): ((word >> j) & 1) ^ int(l < 0) for j, l in enumerate(ordered)}
        price = 0
        for p, (plus, minus) in banks.items():
            costs = [sum(all(raw[abs(l)] == (l < 0) for l in row) for row in side)
                     for side in (plus, minus)]
            raw[p] = int(costs[1] < costs[0])
            price += min(costs)
        assert literal_score(old, raw) == price
        lifted = _physical_word(hidden, old, kind, mapping, raw, price)
        assert literal_score(hidden, lifted) == price
        return price

    # Witness the exact cost jump to either side of the strict cutoff 180.
    costs = []
    for t in (0, 5, 6):
        block = [0]*t+[1]*(15-t)
        word = sum(x << (2*j) for j, x in enumerate(block*2))
        costs.append(emit(word))
    assert costs == [0, 160, 192]
    # One predetermined quantile and five random tapes at each activity.
    assert t == 6
    challenge = word | (2 << 12)
    visits = []
    for u in HOT:
        for j in range(6):
            if j:
                y = rng.getrandbits(60) & ~1
                q = F(rng.getrandbits(256), 1 << 256)
            else:
                y = challenge
                assert y & 3 == 0 and y.bit_count() & 1
                q = F(1, 2)-F(1, 2**19)

            def threshold(t, c):
                return (1-c*(-1)**(y & t).bit_count())/2

            def take(t, c):
                return emit(y | int(q >= threshold(t, c)))

            visits.append((take((1 << 60)-1, u), take(3, u), take(3, F(0))))
            if not j:
                assert visits[-1] == (192, 160, 192)
    print("literal layout, clauses, threshold controls and common draws", kind, len(hidden), costs, visits)


def main():
    constants()
    fair, direct, winners = best_character()
    assert len(winners) == 2 and all({a, b} == {(0, 0), (1, 0)} for a, b, _ in winners)
    best = winners[0][-1]
    assert best < 0 < direct
    print("unweighted probability", fair/2**60)
    for u in (*HOT, F(255, 257)):
        w = (1-u)/(1+u)
        bias = (1-w**63)/(1+w**63)
        for tag, c in [("ideal", bias), ("circuit", u)]:
            a, b = ((fair-c*x)/2**60 for x in (direct, best))
            assert a < F(fair, 2**60) < b
            print("u, state, direct, rotated", u, tag, float(a), float(b))
    small_circuit()
    for kind in (False, True):
        numbered(kind)


if __name__ == "__main__":
    main()
