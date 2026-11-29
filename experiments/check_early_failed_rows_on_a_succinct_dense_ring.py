"""Literal failures, exact finite menus, oracle polynomials and coherent sample indices."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import comb
from random import Random

from check_sat_loss_at_five_row_junctions import print_native
from check_succinct_signed_packets_for_circuit_acceptance import passes
from early_failed_rows_on_a_succinct_dense_ring import EarlyRing, failed_label, sampled_minimum, sound_rank_value


def literal_words(stats):
    rng = Random(71903)
    for m in range(4):
        k = 1 << m
        tables = list(range(1 << k)) if m <= 2 else [0, 1, 65, 254, 255]
        for copies in (1, 3):
            def forbidden(_):
                raise AssertionError("The proposed optimum queried the circuit")
            public = EarlyRing(m, forbidden, copies)
            for table in tables:
                ring = EarlyRing(m, lambda y: table >> y & 1, copies)
                rows = [ring.source_row(j) for j in range(ring.rows)]
                assert len({tuple(sorted(c)) for c in rows}) == len(rows)
                degree = Counter(abs(v) for c in rows for v in c)
                assert set(degree) == set(range(1, ring.sites+1)) and max(degree.values()) <= 16
                active = [i for i in range(ring.cells) if ring.active(i)]
                assert len(active) == copies*(3*k+1+table.bit_count()) and 32*len(active) > 3*len(rows)
                assert [j for j, c in enumerate(rows) if not passes(c, 0)] == [8*i for i in active]
                words = range(1 << ring.sites) if m == 0 and copies == 1 else (rng.getrandbits(ring.sites) for _ in range(2))
                for word in words:
                    assert sum(not passes(c, word) for c in rows) >= len(active)
                    stats["original losses at explicit old words"] += 1
                stats["proper source rows checked for uniqueness"] += len(rows)
                for mode, dec in (("bare", False), ("decorated", True)):
                    root, last, blocks = print_native(rows, dec)
                    native = [row for block in blocks for row in block]
                    assert all(ring.native_row(j, dec)==row for j, row in enumerate(native))
                    assert len({tuple(sorted(row)) for row in native}) == len(native)
                    for anchor in (0, 1):
                        bits = [0]+[public.optimal_bit(j, dec, anchor) for j in range(1, last+1)]
                        observed = [j for j, row in enumerate(native)
                                    if not any(bits[abs(lit)] == (lit > 0) for lit in row)]
                        assert observed == [failed_label(i, mode, anchor) for i in active]
                        stats["literal native rows at circuit-independent complete optima"] += len(native)
                    assert root==ring.sites+1


def menus(stats):
    rng = Random(8174)
    for k in range(1, 9):
        words = range(1 << k)
        for rank in range(1, k+1):
            eligible = []
            for word in words:
                ones = [j for j in range(k) if word >> j & 1]
                eligible.append(sum(1 << j for j in ones[:rank]))
            for q in range(k+1):
                sets = [sum(1<<j for j in chosen) for chosen in combinations(range(k), q)]
                worst = len(sets)
                for word in words:
                    count = sum(bool(sample & eligible[word]) or (not sample & word and word.bit_count() < rank)
                                for sample in sets)
                    worst = min(worst, count)
                assert Fraction(worst, len(sets)) == sound_rank_value(k, rank, q)
                if q < k-rank+1:
                    assert worst < len(sets)
                else:
                    assert worst == len(sets)
                stats["table and sample pairs in hard query menus"] += len(sets)*(1<<k)
            # Canonical early/padding bits can be arbitrary away from the endpoint promises.
            for _ in range(8):
                pad = {0} | {x for x in words if x.bit_count() < rank and rng.randrange(2)}
                y = max(pad, key=int.bit_count)
                star = [y | (1<<i) for i in range(k) if not (y >> i & 1)]
                assert len(star) >= k-rank+1 and all(other not in pad for other in star)
                stats["canonical-tag sensitive edges"] += len(star)


def amplitude_roots(stats):
    for k in range(1, 28):
        for rank in range(1, k+1):
            degree = k-rank+1
            # Symmetrization of the genuine prefix-no-hit amplitude on the level of weight h.
            values = [Fraction(comb(k-h, degree), comb(k, degree)) for h in range(k+1)]
            assert values[0] == 1 and all(value == 0 for value in values[rank:])
            for step in range(degree):
                values = [b-a for a, b in zip(values, values[1:])]
            assert values and len(set(values))==1 and values[0] != 0
            for j in range(k):
                assert comb(k-1, rank-1)*k == rank*comb(k, rank)
            stats["attained exact polynomial degrees and root sets"] += 1
            stats["coordinate-restricted weight-b adversary stars"] += k


def coherent_indices(stats):
    for output_bits, samples_bits in ((2, 2), (2, 3), (3, 2)):
        size = 1 << output_bits
        samples = 1 << samples_bits
        counts = {(a, b): Counter() for a, b in combinations(range(samples), 2)}
        for columns in product(range(size), repeat=samples_bits+1):
            images = []
            for j in range(samples):
                word = columns[-1]
                for i in range(samples_bits):
                    if j >> i & 1:
                        word ^= columns[i]
                images.append(word)
            for a, b in counts:
                counts[a, b][images[a], images[b]] += 1
        for histogram in counts.values():
            assert len(histogram) == size**2 and len(set(histogram.values())) == 1
            stats["pairwise-independent affine image pairs"] += sum(histogram.values())
    rng = Random(819)
    for table in range(1, 256):
        rank = min(3, table.bit_count())
        result = sampled_minimum(lambda j: (table >> j) & 1, 8, rank, rng)
        assert result is None or table >> result & 1
        stats["verified sampled-minimum actual hits or abstentions"] += 1
    # Apply the actual physical membership phase and one diffusion on a 16-address superposition.
    for mode, dec in (("bare", False), ("decorated", True)):
        for table in range(256):
            ring = EarlyRing(3, lambda y: table >> y & 1)
            labels = [failed_label(i, mode) for i in range(16)]
            for ceiling in (4, 9, 16):
                marks = []
                for i, label in enumerate(labels):
                    row = ring.native_row(label, dec)
                    marks.append(i < ceiling and not any(ring.optimal_bit(abs(lit), dec) == (lit > 0) for lit in row))
                phases = [1-2*int(bit) for bit in marks]
                mean = Fraction(sum(phases), len(phases))
                after = [2*mean-t for t in phases]
                p = Fraction(sum(marks), len(marks))
                assert sum(x*x for x in after)/len(after) == 1
                assert sum(x*x for x, yes in zip(after, marks) if yes)/len(after) == p*(3-4*p)**2
                stats["physical phase and diffusion amplitudes"] += len(after)


def main():
    stats = Counter()
    literal_words(stats)
    menus(stats)
    amplitude_roots(stats)
    coherent_indices(stats)
    for name, count in stats.items():
        print(count, name)


if __name__ == "__main__":
    main()
