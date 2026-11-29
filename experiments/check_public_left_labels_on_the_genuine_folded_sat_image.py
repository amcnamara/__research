"""Public left truth-table defaults, two genuine right dictators and their full scores."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import comb, prod
from random import Random

from balanced_pivot_degree_reduction import common_price
from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import literal_score, transformed
from check_unequal_pivot_stars_from_folded_queries import character, flip_masks
from opposed_endpoint_choices_on_compact_sat_stars import complete_printed_exterior, price_exterior


def walsh(table):
    return [sum(character(mask, x) * value for x, value in enumerate(table))
            for mask in range(len(table))]


def diffuse_left_tests():
    # A truth table has four left entries. Enumerate all odd response functions on it.
    profiles = list(product(range(4), repeat=4))
    left = []
    for code in range(256):
        half = [1 - 2 * ((code >> i) & 1) for i in range(8)]
        left.append(half + [-a for a in reversed(half)])
    bounds = [max(map(abs, walsh(table))) for table in left]
    comparisons = 0
    for fibre in profiles:
        if sum(fibre) % 2 == 0:
            continue
        for q in (F(1, 2), F(3, 4)):
            kernel = [prod(q**s if f >> i & 1 else (-1)**s for i, s in enumerate(fibre))
                      for f in range(16)]
            assert sum(map(abs, walsh(kernel))) == 16
            den = max(k.denominator if isinstance(k, F) else 1 for k in kernel)
            scaled = [int(value * den) for value in kernel]
            for table, bound in zip(left, bounds):
                assert abs(sum(a*b for a, b in zip(table, scaled))) <= bound*den
                comparisons += 1
    for count in (2, 4, 8):
        majority = [1 if (x & ((1 << (count-1))-1)).bit_count() > (count-1)//2 else -1
                    for x in range(1 << count)]
        assert F(max(map(abs, walsh(majority))), 1 << count) == majority_atom(count)
    assert majority_atom(512) > F(1, 32) > majority_atom(1024)
    return comparisons


def majority_atom(count):
    return F(comb(count-2, (count-2)//2), 2**(count-2))


def sparse_price(fibre, q):
    m = sum(fibre)
    return sum((-1)**s * (q**s + q**(m-s)) for s in fibre) / (2*len(fibre))


def partitions(total, limit):
    if not total:
        yield ()
    for first in range(1, min(total, limit)+1):
        for rest in partitions(total-first, first):
            yield (first,) + rest


def sparse_spectral_checks():
    cells = masks = 0
    for n in (5, 8, 16):
        for m in range(1, 16, 2):
            for profile in partitions(m, m):
                if len(profile) > n:
                    continue
                fibre = profile + (0,)*(n-len(profile))
                for q in (F(1, 2), F(3, 4), 1-F(2, 2**25)):
                    top = (1+q)*(n-2)/(2*n)
                    value = sparse_price(fibre, q)
                    assert (value == top) if m == 1 else (value < top)
                    cells += 1
                if n == 5 and m <= 5:
                    projection = tuple(i for i, s in enumerate(fibre) for _ in range(s))
                    num, den = 1, 8
                    expected = sparse_price(fibre, 1-F(2*num, den))
                    direct = 0
                    for t in range(n):
                        for majority in (0, 1):
                            f = ((1 << n)-1 if majority else 0) ^ (1 << t)
                            for flip, weight in flip_masks(f, projection, num, den):
                                # Odd agreement is the XOR of the three literal truth bits.
                                direct += (2*((majority + flip.bit_count()) % 2)-1)*weight
                                masks += 1
                    assert F(direct, 2*n*den**m) == expected
    return cells, masks


def signed_source(n=99, switch=True):
    triples = [tuple((i+j) % n for j in range(3)) for i in range(n)]
    triples.extend(tuple(2*(i+j+d) % n for j in range(3))
                   for d in (0, 1) for i in range(0, n, 3))
    gauge = set(triples[0]) if switch else set()
    rows = [tuple((v+1) if v in gauge else -(v+1) for v in sorted(triple))
            for triple in triples]
    assert len({tuple(map(abs, row)) for row in rows}) == len(rows) == 5*n//3
    plant = [int(v in gauge) for v in range(n)]
    incident = [[] for _ in plant]
    labels = []
    for rid, row in enumerate(rows):
        names = [abs(lit)-1 for lit in row]
        allowed = [w for w in range(8)
                   if any(((w >> j) & 1) ^ (lit < 0) for j, lit in enumerate(row))]
        assert len(allowed) == 7
        planted = sum(plant[v] << j for j, v in enumerate(names))
        assert planted in allowed
        maximum = max(allowed)
        labels.append((planted, maximum))
        for j, v in enumerate(names):
            incident[v].append((rid, (maximum >> j) & 1))
    assert all(len(bank) == 5 for bank in incident)
    if switch:
        assert any(min(row) > 0 for row in rows) and any(max(row) < 0 for row in rows)
    return plant, incident, labels


def source_probabilities():
    stats = []
    pairs = 0
    for switch in (False, True):
        plant, incident, _ = signed_source(switch=switch)
        zeros = [sum(bit == 0 for _, bit in bank) for bank in incident]
        xi = F(sum(d*d+(5-d)**2 for d in zeros), 25*len(plant))
        for v, w in product(range(len(plant)), repeat=2):
            coupled = Counter((a, b) for _, a in incident[v] for _, b in incident[w])
            expected = [zeros[v], 5-zeros[v]], [zeros[w], 5-zeros[w]]
            assert all(coupled[a, b] == expected[0][a]*expected[1][b]
                       for a, b in product(range(2), repeat=2))
            pairs += 25
        stats.append((xi, sorted(Counter(zeros).items())))
    assert stats[0][0] == F(97, 165)
    xi = stats[1][0]
    assert xi < F(16, 25)
    eta, u = F(1, 2**25), 128
    bar_e = eta**2/(1-eta)
    price = common_price(15, F(1, 4))-(xi**(u//2)+bar_e)/4-55*eta
    assert price > F(939, 10000) > F(3, 32)
    # Bank-equality rates are (1-e)(1 +/- b)/2. Disagreement is bilinear in them.
    for b, e in product((F(-1), F(1, 3), F(0), F(1)), (F(0), F(1, 8))):
        a, c = (1-e)*(1+b)/2, (1-e)*(1-b)/2
        assert a*c+(1-a)*(1-c) == (1+e*e-(1-e)**2*b*b)/2
    comparison_floor = (1-xi**u)/2 - 55*eta
    assert comparison_floor > F(499998, 10**6)
    assert bar_e+55*eta < F(2, 10**6)
    assert 435*F(4, 5)**u/(1-eta) < eta
    sparse_error = (F(1, 2**u) + bar_e/2)/(1-eta-435*F(4, 5)**u)
    assert sparse_error < F(1, 10**15)
    t = F(1, 32)
    diffuse = ((F(61, 59)*(t+eta)/(1-eta)+eta)/(1-eta)) + 23*eta
    assert diffuse+32*eta < F(1, 25)
    return stats, pairs, price, sparse_error, comparison_floor


def literal_trace(seed, count, sparse):
    """Reveal actual table positions used by the two shared dictators on distinct scopes."""
    rng = Random(seed)
    plant, incident, labels = signed_source()
    u = 128
    top = (1 << u)-1
    rows, bad, honest, true_pivots, default_pivots = [], {}, {}, {}, {}
    for p in range(1, count+1):
        chosen = [rng.randrange(len(plant)) for _ in range(u)]
        zp = sum(plant[v] << i for i, v in enumerate(chosen))
        rare = rng.getrandbits(u)
        default = int(rare == top)
        values = {top: 0}

        def f(position):
            if sparse:
                return int(position == rare) ^ default
            if position not in values:
                values[position] = rng.randrange(2)
            return values[position]

        true_pivots[p], default_pivots[p] = f(zp), default
        seen = set()
        for slot in range(30):
            bank = int(slot >= 15)
            selected = [rng.choice(incident[v]) for v in chosen]
            scope = tuple(rid for rid, _ in selected)
            assert scope not in seen
            seen.add(scope)
            zm = sum(bit << i for i, (_, bit) in enumerate(selected))
            same_label = all(labels[rid][0] == labels[rid][1] for rid in scope)
            if same_label:
                assert zm == zp
            # Bit one is the optional channel. Choose one level of the supported schedule.
            def pair(position):
                first = rng.randrange(2)
                flip = (not (f(position) ^ bank)) or (rng.randrange(2**25) == 0)
                return first, first ^ int(flip)

            at_max = pair(zm)
            at_plant = at_max if same_label else pair(zp)
            names = (count+2*len(rows)+1, count+2*len(rows)+2)
            signed = []
            for name, folded_sign, planted_bit in zip(names, at_max, at_plant):
                bad[name] = 0
                honest[name] = planted_bit ^ folded_sign
                signed.append(-name if folded_sign else name)
            rows.append(((-p if bank else p), *signed))
    true_word = honest | true_pivots
    assert literal_score(rows, true_word) == 0
    errors = []
    for exterior in (bad, honest):
        word = exterior | default_pivots
        errors.append(sum(sum(word[abs(v)] ^ (v < 0) for v in row) % 2 == 0 for row in rows))
    return rows, bad, honest, errors


def physical_traces():
    sparse_rows, _, _, sparse_errors = literal_trace(7724, 64, True)
    assert sparse_errors == [0, 0]
    companion_scores = []
    for seed in (33407, 33409):
        rows, bad, _, _ = literal_trace(seed, 96, False)
        companion_scores.append(price_exterior(rows, bad).failed_rows)
    rows, bad, honest, _ = literal_trace(33408, 96, False)
    prices = [price_exterior(rows, x) for x in (bad, honest)]
    old_scores = [price.failed_rows for price in prices]
    assert 32*old_scores[0] > 3*len(rows) and old_scores[1] == 0
    assert prices[0].comparison_error > F(47226, 100000)
    assert prices[1].comparison_error == 0
    rng = Random(1998)
    reports = []
    for decorated in (False, True):
        _, _, blocks = print_native(rows, decorated)
        printed, naming = transformed([row for block in blocks for row in block], rng)
        for exterior, expected in zip((bad, honest), old_scores):
            boundary = {abs(naming[v]): bit ^ (naming[v] < 0) for v, bit in exterior.items()}
            word, price = complete_printed_exterior(printed, boundary)
            assert price.failed_rows == literal_score(printed, word) == expected
        reports.append((len(printed), *old_scores))
    return (len(sparse_rows), sparse_errors), reports, companion_scores, prices[0].comparison_error


if __name__ == "__main__":
    print("Fourier comparisons for all 256 odd left functions:", diffuse_left_tests())
    print("One-exception eigenvalues and direct channel terms:", sparse_spectral_checks())
    stats, pairs, price, sparse, comparison_floor = source_probabilities()
    print("Literal 99-site concentration and degree histograms:", stats, "pair trials:", pairs)
    print("Full default loss floor, sparse error ceiling and comparison floor:",
          float(price), float(sparse), float(comparison_floor))
    print("Sparse training and complete native traces:", physical_traces())
