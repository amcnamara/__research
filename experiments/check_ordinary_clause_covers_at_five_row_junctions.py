"""Native, signed-cover, and hidden-fiber checks for the ordinary source pair."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import permutations, product
from math import prod
from random import Random

from check_affine_xor_path_evidence import direct_loss
from check_parity_scores_at_five_row_junctions import realize_source_word
from check_sat_loss_at_five_row_junctions import literal_controls
from ordinary_clause_covers_at_five_row_junctions import (
    normalized_promise_interval, opposite_port_word, ordinary_cover, walk_return,
)
from parity_scores_at_five_row_junctions import COLD, thermal_table
from winding_at_signed_five_row_junctions import floor_log2


def truth(row, bits):
    return tuple(bits[abs(v)] ^ (v < 0) for v in row)


def sign(x):
    return 1 - 2 * x


def walsh_controls(rng):
    counts = [0, 0]
    for order in (1, 2, 4, 8, 16, 32):
        rows = ordinary_cover(order, 1, False)
        sites = 4 * order + 2
        matrix = [[sign((i & j).bit_count() % 2) for j in range(order)]
                  for i in range(order)]
        for i, j in product(range(order), repeat=2):
            assert sum(a*b for a, b in zip(matrix[i], matrix[j])) == order * (i == j)
            counts[0] += 1
        words = range(1 << sites) if order <= 2 else (rng.getrandbits(sites) for _ in range(12))
        for word in words:
            bits = {v: word >> (v-1) & 1 for v in range(1, sites+1)}
            sums = [0] * 8
            for row in rows:
                a, b, c = (sign(x) for x in truth(row, bits))
                for k, value in enumerate((1, a, b, c, a*b, a*c, b*c, a*b*c)):
                    sums[k] += value
            differences = [sign(bits[j]) - sign(bits[j+1]) for j in range(1, sites, 2)]
            triple = differences[-1] * sum(matrix[i][j] * differences[i] * differences[order+j]
                                            for i, j in product(range(order), repeat=2))
            assert sums[1:7] == [0] * 6 and sums[7] == triple
            assert 8 * direct_loss(rows, bits) == sums[0] + triple
            assert order * triple**2 <= len(rows)**2
            counts[1] += 1
    return counts


def scramble(rows, sheets, rng):
    n = max(abs(v) for row in rows for v in row) // sheets
    gauges = [rng.sample(range(sheets), sheets) for _ in range(n)]
    result = []
    for pos in range(0, len(rows), sheets):
        for row in rng.sample(rows[pos:pos+sheets], sheets):
            new = []
            for v in row:
                base, old = divmod(abs(v)-1, sheets)
                new.append(sign(v < 0) * (1 + base*sheets + gauges[base][old]))
            result.append(tuple(new))
    return result


def check_cover(rows, base, sheets):
    scopes = set()
    adjacent = defaultdict(set)
    for f, reference in enumerate(base):
        block = rows[f*sheets:(f+1)*sheets]
        for port, v in enumerate(reference):
            expected = {sign(v < 0) * (1+(abs(v)-1)*sheets+j) for j in range(sheets)}
            assert {row[port] for row in block} == expected
        for row in block:
            scope = tuple(map(abs, row))
            assert len(set(scope)) == 3 and scope not in scopes
            scopes.add(scope)
            a, b, c = scope
            adjacent[a].update((b, c))
            adjacent[b].add(a)
            adjacent[c].add(a)
    seen, stack = {1}, [1]
    while stack:
        extra = adjacent[stack.pop()] - seen
        seen.update(extra)
        stack.extend(extra)
    assert seen == set(adjacent)
    return 3 * len(rows)


def cycle_length(perm):
    i, length = perm[0], 1
    while i:
        i = perm[i]
        length += 1
    return length


def bp_history(rows, sheets, weights, rounds):
    """Unnormalized literal sum-product in a finite field, including arbitrary base colors."""
    prime = 65537
    table = [w.numerator * pow(w.denominator, -1, prime) % prime for w in weights]
    edges = defaultdict(list)
    outgoing = {}
    for f, row in enumerate(rows):
        for p, v in enumerate(row):
            edges[abs(v)].append((f, p))
            seed = abs(v) - 1
            outgoing[f, p] = (1 + seed//sheets, 2 + p + f//sheets)
    history = []
    for _ in range(rounds):
        incoming = {}
        beliefs = []
        for f, row in enumerate(rows):
            accum = [[0, 0] for _ in row]
            norm = 0
            for bits in product(range(2), repeat=3):
                w = table[sum(b ^ (v < 0) for b, v in zip(bits, row))]
                entries = [outgoing[f, p][bits[p]] for p in range(3)]
                norm += w * prod(entries)
                for p, bit in enumerate(bits):
                    accum[p][bit] += w * entries[(p+1) % 3] * entries[(p+2) % 3]
            beliefs.append(norm % prime)
            for p, pair in enumerate(accum):
                incoming[f, p] = tuple(value % prime for value in pair)
        for v in sorted(edges):
            incident = edges[v]
            prefix = [(1, 1)]
            for edge in incident:
                prefix.append(tuple(a*b % prime for a, b in zip(prefix[-1], incoming[edge])))
            beliefs.extend(prefix[-1])
            tail = (1, 1)
            for edge, head in zip(reversed(incident), reversed(prefix[:-1])):
                outgoing[edge] = tuple(a*b % prime for a, b in zip(head, tail))
                tail = tuple(a*b % prime for a, b in zip(tail, incoming[edge]))
        history.append(tuple(beliefs))
    return history


def low_loss_word(sheets):
    """Lift one base word attaining 896 losses per sheet for order 32."""
    order = 32
    right = [((j & 3) == 3) ^ ((j & 12) == 12) for j in range(order)]
    transform = [sum(sign(b ^ ((i & j).bit_count() % 2)) for j, b in enumerate(right))
                 for i in range(order)]
    assert sum(map(abs, transform)) == 128
    left = [value > 0 for value in transform]
    base = [bit ^ tag for bit in (*left, *right, 0) for tag in range(2)]
    return {1+i*sheets+j: value for i, value in enumerate(base) for j in range(sheets)}


def geometric_controls(rng):
    totals = [0, 0, 0, 0]
    for order, sheets in ((1, 2), (2, 4), (4, 6), (32, 2), (1, 16)):
        base = ordinary_cover(order, 1, False)
        pair = []
        for planted in (False, True):
            rows = ordinary_cover(order, sheets, planted)
            noisy = scramble(rows, sheets, rng)
            for graph in (rows, noisy):
                totals[0] += check_cover(graph, base, sheets)
                ab = walk_return(graph, sheets, ((0, 0, 1), (1, 1, 0)))
                ac = walk_return(graph, sheets, ((0, 0, 2), (2, 2, 0)))
                assert cycle_length(ab) == (sheets if planted else 1)
                assert cycle_length(ac) == (1 if planted else sheets)
                assert (ac if planted else ab) == tuple(range(sheets))
                totals[1] += 2
                witness = opposite_port_word(graph)
                assert (witness is not None) == planted
                if planted:
                    assert direct_loss(graph, witness) == 0
            pair.append(noisy)
            if order == 32:
                values = opposite_port_word(rows) if planted else low_loss_word(sheets)
                assert direct_loss(rows, values) == (0 if planted else 896*sheets)
                word = sum(bit << (v-1) for v, bit in values.items())
                for dec in (False, True):
                    totals[2] += realize_source_word(rows, word, dec)
            if not planted:
                straight = [tuple(sign(v < 0) * (1+(abs(v)-1)*sheets+j) for v in row)
                            for row in base for j in range(sheets)]
                assert sum(a != b for a, b in zip(rows, straight)) == sheets
                for _ in range(12):
                    bits = {n: rng.randrange(2) for n in range(1, (4*order+2)*sheets+1)}
                    assert abs(direct_loss(rows, bits)-direct_loss(straight, bits)) <= sheets
        if order <= 4:
            for dec in (False, True):
                for temp in (COLD, F(1, 2)):
                    left, right = [bp_history(rows, sheets, thermal_table(dec, temp), 4) for rows in pair]
                    assert left == right
                    totals[3] += sum(map(len, left))
    return totals


def finite_partitions():
    # Independent histogram of all named source assignments on the smallest connected pair.
    result = []
    for planted in (False, True):
        rows = ordinary_cover(1, 2, planted)
        profiles = Counter()
        for word in range(1 << 12):
            bits = {j: word >> (j-1) & 1 for j in range(1, 13)}
            hist = Counter(sum(truth(row, bits)) for row in rows)
            profiles[tuple(hist[k] for k in range(4))] += 1
        assert sum(profiles.values()) == 4096
        for dec in (False, True):
            weights = thermal_table(dec)
            floor = 36 if dec else 18
            z = sum(count * prod((w/floor)**a for w, a in zip(weights, profile))
                    for profile, count in profiles.items())
            result.append(floor_log2(z))
    return result


def hidden_fibers(rng):
    comparisons = conditional = 0
    for order, sheets in ((1, 4), (2, 2)):
        base = ordinary_cover(order, 1, False)
        rows = ordinary_cover(order, sheets, True)
        actions = tuple(permutations(range(sheets)))
        for _ in range(3):
            bits = {v: rng.randrange(2) for v in range(1, (4*order+2)*sheets+1)}
            expected = 0
            for a, b, c in base:
                a0, b0, c0 = [(abs(v)-1)*sheets + 1 for v in (a, b, c)]
                bad_b = sum(bits[b0+j] == (b < 0) for j in range(sheets))
                bad_ac = sum(bits[a0+j] == (a < 0) and bits[c0+j] == (c < 0)
                             for j in range(sheets))
                expected += F(bad_b * bad_ac, sheets)
            total = count = 0
            transcripts = defaultdict(list)
            for gauges in product(actions, repeat=2*order):
                moved = bits.copy()
                for i, perm in enumerate(gauges, 2*order):
                    for j, new in enumerate(perm):
                        moved[1+i*sheets+j] = bits[1+i*sheets+new]
                value = direct_loss(rows, moved)
                total += value
                count += 1
                # An adaptive inverse read in a second fiber, following one forward read.
                answer = gauges[0][0]
                inverse = gauges[1].index(answer)
                transcripts[answer, inverse].append(value)
            assert total == expected * count
            for values in transcripts.values():
                assert abs(F(sum(values), len(values)) - expected) <= 2 * (2 * 4*order)
                conditional += 1
            comparisons += count
    return comparisons, conditional


def read_alternating_word(order, sheets, rng):
    gauges = [rng.sample(range(sheets), sheets) for _ in range(2*order)]
    rows = ordinary_cover(order, sheets, True)
    revealed = [{perm[j] for j in range(0, sheets, 2)} for perm in gauges]
    bits = {1+i*sheets+j: j % 2 for i in range(4*order+2) for j in range(sheets)}
    for i, even in enumerate(revealed, 2*order):
        for j in range(sheets):
            bits[1+i*sheets+j] = int(j not in even)
    hidden = []
    for a, b, c in rows:
        base, old = divmod(abs(b)-1, sheets)
        new = 1+base*sheets+gauges[base-2*order][old]
        hidden.append((a, sign(b < 0)*new, c))
    assert direct_loss(hidden, bits) == 0
    return sum(map(len, revealed))


def main():
    rng = Random(24681)
    print("Hadamard pairs and Walsh words", *walsh_controls(rng), flush=True)
    print("port incidences, loop returns, literal rows, field belief entries",
          *geometric_controls(rng), flush=True)
    print("microscopic assignments", *(literal_controls(d) for d in (False, True)), flush=True)
    print("small connected normalized log2 floors (NO-design then YES-design, bare/decorated)",
          *finite_partitions(), flush=True)
    print("private relabelings and two-read conditional means", *hidden_fibers(rng), flush=True)
    assert read_alternating_word(32, 6, rng) == 192
    n, s = 130, 8192
    assert 32 * F(3, 16)**2 > 1 and F(s, 8)*(1-F(3, 16)) == 832
    assert 831 >= 3*s//32 and 256*831 - n - 3*s == 188030 > 18*s
    assert 21*s-n == 171902
    for perfect in (False, True):
        lo, hi = normalized_promise_interval(n, s, perfect)
        assert hi - lo < 18*s
    assert 2*F(64**2, 64*256**2) == F(1, 512)
    assert 2*F((64-4096//128)**2, 64*256**2) == F(1, 2048)
    print("certified NO gap >188030 bits per sheet, edit and unedited rates 1/2048 and 1/512")


if __name__ == "__main__":
    main()
