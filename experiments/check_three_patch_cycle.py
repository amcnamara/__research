"""Exact two-patch exchanges, histogram invariance and complete labeled layouts."""

from fractions import Fraction as F
from itertools import permutations, product
from math import isqrt
from random import Random

from growing_cycle_pattern_histograms import histogram
from joined_pairwise_source import bit, buffer_checks, gate_checks, grow
from sampler_local_views import mgg_edges
from three_patch_cycle_layout import certified_sizes, cycle_layout, maximum_edges


def label_checks():
    total = triples = 0
    for n, a, coupling, width in ((2048, 1, 1, 1), (4096, 1, 1, 1), (4096, 2, 1, 2)):
        slots, centers, patches, donors, order = cycle_layout(n, a, coupling, 0, width)
        side = isqrt(3*n-1)+1
        edges = mgg_edges(side)
        adjacency = {tuple(sorted(edge)) for edge in edges}
        assert len(slots) == len(set(slots.values())) == 3*n and centers
        assert order[-1] == ("probe",) and len(order) == len(set(order))
        assert len(order) == a*(11*n+side**2+2*coupling*len(edges))+1
        lookup = {v: j for j, (_, region) in enumerate(patches) for v in region}
        positions = [[] for _ in patches]
        for i, key in enumerate(order[:-1]):
            kind = key[0]
            if kind == "eq":
                hosts = edges[key[1]]
            elif kind == "reward":
                hosts = (key[1],)
            elif kind == "pin":
                hosts = (slots[key[:2]],)
            else:
                hosts = (slots[key[:3]],)
            touched = {lookup[v] for v in hosts if v in lookup}
            assert len(touched) <= 1
            if touched:
                positions[touched.pop()].append(i)
        run = a*((width+a-1)//a)
        for j, (indices, allowed) in enumerate(zip(positions, donors)):
            assert indices and all(y-x == run+1 for x, y in zip(indices, indices[1:]))
            for endpoint in indices+[indices[-1]+run+1]:
                assert all(w[0] == "pin" and w[1] in allowed for w in order[endpoint-run:endpoint])
            group = centers[j//2][:2] if j % 2 == 0 else centers[j//2][2:]
            seed = patches[j][0]
            for v in group:
                assert slots["pin", v] in seed
                assert all(slots["gate", end, d] in seed for end in (v, v+1) for d in range(2))
            if len(group) == 2:
                assert tuple(sorted(slots["pin", v] for v in group)) in adjacency
        assert 0 not in lookup
        total += len(order)
        triples += len(centers)
    return total, triples


def strength_checks():
    for a, j in ((400000, 16), (2000000, 16), (10000000, 60)):
        radius, buffer = certified_sizes(a, j)
        zero_bits = a//2560-1
        gap_bits = 7*(1+((a+1278)//1279+2)*(8*j+6))+1
        assert 1+12*zero_bits-(zero_bits-8)*(radius+1) <= -gap_bits-11
        assert 100000*(maximum_edges(radius, a, j)+1) < 1 << (buffer-gap_bits)
    assert certified_sizes(2000000, 16) == (1915, 1474711)


PAIR, SINGLE = 0b000001111, 0b011100000
SEEDS = (PAIR, 0b011000000)
INTERIOR = PAIR | SINGLE
RING = [(1 << ((i-1) % 9)) | (1 << ((i+1) % 9)) for i in range(9)]


def scalar_row(zero, q):
    walls = sum(bit(zero, i) != bit(zero, (i+1) % 9) for i in range(9))
    common = q**(2*(9-walls))
    for i in range(9):
        if bit(INTERIOR, i):
            common *= q+1 if bit(zero, i) else 2*q
    row = []
    for raw in range(8):
        weight = common
        for j, (pin, gate) in enumerate(((1, 0), (2, 3), (6, 7))):
            value = bit(raw, j)
            weight *= 1 if value and bit(zero, pin) else q
            weight *= q*q+1 if value or bit(zero, gate) else 2*q
        row.append(weight)
    return tuple(row)


def covariance(row, i, j):
    z = sum(row)
    mean = lambda sites: F(sum(w for bits, w in enumerate(row)
                              if all(bit(bits, k) for k in sites)), z)
    return mean((i, j))-mean((i,))*mean((j,))


def asymmetry(row):
    return covariance(row, 0, 1)-covariance(row, 0, 2)


def exchange_checks(q):
    rows = {s: scalar_row(s, q) for s in range(512)}
    wired = {s: row for s, row in rows.items() if not s & ~INTERIOR}
    reference = [sum(row[j] for row in wired.values()) for j in range(8)]
    assert covariance(reference, 0, 1) > 0 and covariance(reference, 0, 2) == 0
    frustrated = [sum(row[j]*(31 if bit(s, 4) != bit(s, 8) else 1) for s, row in rows.items()
                      if s.bit_count() < 5) for j in range(8)]
    assert (asymmetry(frustrated) < 0) == (q == 7)
    physical, errors, exchanges = [], [], 0
    for future in range(2):
        fixed = 2+future
        weight = {}
        for s, row in rows.items():
            if s.bit_count()+fixed < 11:
                outer = (31 if bit(s, 4) != bit(s, 8) else 1)*(1+future*(2+bit(s, 8)))
                weight[s] = tuple(outer*x for x in row)
        physical.append([sum(row[j] for row in weight.values()) for j in range(8)])
        bad = 0
        for s, row in weight.items():
            for z, other in wired.items():
                left, right = (grow(seed, seed | s | z, RING) for seed in SEEDS)
                outside = fixed+(s & ~INTERIOR).bit_count()
                if left & ~PAIR or right & ~SINGLE or outside+INTERIOR.bit_count() >= 11:
                    bad += sum(row)*sum(other)
                    continue
                assert not left & right
                flips = (s ^ z) & (left | right)
                moved, second = weight[s ^ flips], wired[z ^ flips]
                # Two proportionality identities imply the entire positive 8 by 8 table.
                for x in range(8):
                    assert row[x]*other[0] == moved[0]*second[x]
                    assert row[0]*other[x] == moved[x]*second[0]
                exchanges += 64
        errors.append(bad)
    for allowed in ((0,), (1,), (0, 1)):
        table = [sum(physical[f][j] for f in allowed) for j in range(8)]
        denom = sum(table)*sum(reference)
        tv = F(sum(abs(a*sum(reference)-b*sum(table)) for a, b in zip(table, reference)), 2*denom)
        assert tv <= F(sum(errors[f] for f in allowed), denom)
        assert abs(asymmetry(table)-asymmetry(reference)) <= 6*tv
    return exchanges, float(asymmetry(frustrated))


def histogram_checks():
    rng, count = Random(4721), 0
    for length in (1, 2, 3, 4, 6):
        collar = max(1, length-1)
        n = 9*(2*collar+1)
        sites = (n//3-2, 2*n//3+1, n-1)
        for _ in range(8):
            fixed = [rng.choice("01") for _ in range(n)]
            for v in sites:
                for distance in range(1, collar+1):
                    fixed[(v-distance) % n] = fixed[(v+distance) % n] = "1"
            for triple in product("01", repeat=3):
                records = []
                for move in permutations(range(3)):
                    word = fixed.copy()
                    for i, v in enumerate(sites):
                        word[v] = triple[move[i]]
                    word = "".join(word)
                    walls = sum(a != b for a, b in zip(word, word[1:]+word[:1]))
                    records.append((walls, word.count("1"), histogram(word, length)))
                assert len(set(records)) == 1
                count += len(records)
    for a, b, c, d in product((1, 3, 9), repeat=4):
        row = [(a, b, c, d)[word.bit_count()] for word in range(8)]
        assert asymmetry(row) == 0
    return count


if __name__ == "__main__":
    strength_checks()
    labels, triples = label_checks()
    print(f"Verified {labels:,} individual labels in layouts with {triples} test triples total, "
          f"{gate_checks()} gate sums and {buffer_checks()} buffered physical traces.")
    results = [exchange_checks(q) for q in (2, 3, 7)]
    print(f"Checked {sum(v[0] for v in results):,} simultaneous swap identities, "
          f"{histogram_checks():,} histogram-preserving permutations and 81 symmetric laws.")
    print("Unshielded covariance differences:", [f"{v[1]:.8f}" for v in results])
