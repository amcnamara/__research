"""Exact ordinary-row energy, relabeling, private excess and robust gap controls."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import prod
from random import Random

from check_random_row_on_the_robust_parity_reprint import full_layout, old_formula, old_loss
from check_sat_loss_at_five_row_junctions import clause_weight, print_native
from signed_pair_summaries_on_affine_sat import clauses_for


T = F(1, 1 << 256)


def evaluate(histogram, t):
    """Value and logarithmic derivative t P'(t) of a counting polynomial."""
    return (sum(c * t**j for j, c in histogram.items()),
            sum(j * c * t**j for j, c in histogram.items()))


def outputs(rows, values, all_words):
    failures = []
    for clause in rows:
        mask = all_words
        for lit in clause:
            val = values[abs(lit)]
            mask &= val if lit < 0 else (all_words ^ val)
        failures.append(mask)
    return failures


def energy_layers(failures, all_words):
    """Bitsets of all assignments grouped by total failure count."""
    layers = [all_words]
    for failed in failures:
        healthy = all_words ^ failed
        layers = [(a & healthy) | (b & failed)
                  for a, b in zip(layers + [0], [0] + layers)]
    assert sum(v.bit_count() for v in layers) == all_words.bit_count()
    return layers


def histogram(layers):
    return {j: bits.bit_count() for j, bits in enumerate(layers) if bits}


def convolve(left, right):
    result = Counter()
    for a, ca in left.items():
        for b, cb in right.items():
            result[a + b] += ca * cb
    return result


def scramble(rows, last, rng):
    names = list(range(1, last + 1))
    rng.shuffle(names)
    rename = {i: a * rng.choice((-1, 1)) for i, a in enumerate(names, 1)}
    order = list(range(len(rows)))
    rng.shuffle(order)
    mixed = []
    for i in order:
        row = [rename[abs(v)] * (1 if v > 0 else -1) for v in rows[i]]
        rng.shuffle(row)
        mixed.append(row)
    assert order != sorted(order) and any(v < 0 for v in rename.values())
    return mixed, rename, order


def private_tables(decorated):
    root, last, (rows,) = print_native([(1, 2, 3)], decorated)
    mixed, rename, order = scramble(rows, last, Random(495 + decorated))
    fillings = 1 << (last - root)
    full = (1 << fillings) - 1
    private = {}
    for j in range(last - root):
        span = 1 << j
        pattern = ((1 << span) - 1) << span
        width = 2 * span
        while width < fillings:
            pattern |= pattern << width
            width *= 2
        private[root + j + 1] = pattern
    tables = {}
    breaks = 0
    for raw, anchor in product(range(8), range(2)):
        values = dict(private)
        values.update({v: full * ((raw >> (v-1)) & 1) for v in (1, 2, 3)})
        values[root] = full * anchor
        switched = {abs(q): values[v] ^ (full if q < 0 else 0)
                    for v, q in rename.items()}
        failed = outputs(rows, values, full)
        received = outputs(mixed, switched, full)
        assert received == [failed[i] for i in order]
        layers = energy_layers(failed, full)
        h = histogram(layers)
        assert h == histogram(energy_layers(received, full))
        minimum = int(raw == 0)
        assert min(h) == minimum and sum(h.values()) == fillings
        tables[raw, anchor] = h
        truth = tuple((raw >> j) & 1 for j in range(3))
        for t in (F(1, 2), T):
            z, derivative = evaluate(h, t)
            assert z == 2 * clause_weight(truth, t, decorated)
            # Mark one physical row, independent of both hidden layer labels.
            row_masses = [sum((layer & f).bit_count() * t**j
                              for j, layer in enumerate(layers) if layer & f)
                          for f in received]
            assert sum(row_masses) == derivative
            assert all(0 <= p <= z for p in row_masses)
            if t == T:
                assert 0 <= derivative/z - minimum <= len(rows) * 8192 * t
                excess = {j - minimum: c for j, c in h.items()}
                assert evaluate(excess, (1 << 160)*t)[0] <= (
                    1 + 8192 * (1 << 160)*t) * evaluate(excess, t)[0]
            breaks += len(row_masses)
    return tables, 16 * fillings, breaks


def quartet_table(tables):
    tests = 0
    for rhs in (0, 1):
        clauses = clauses_for(((1, 2, 3),), rhs)
        for raw, root in product(range(8), range(2)):
            parts = []
            for clause in clauses:
                truth = sum((((raw >> (abs(v)-1)) & 1) ^ (v < 0)) << j
                            for j, v in enumerate(clause))
                parts.append(tables[truth, root])
            h = Counter({0: 1})
            for part in parts:
                h = convolve(h, part)
            assert min(h) == ((raw.bit_count() & 1) ^ rhs)
            t = T
            z, derivative = evaluate(h, t)
            terms = [evaluate(part, t) for part in parts]
            assert z == prod(a for a, _ in terms)
            assert derivative / z == sum(b / a for a, b in terms)
            tests += 1
    return tests


def section(decorated):
    terms = 0
    for neg in range(8):
        clause = tuple(-i if neg & (1 << (i-1)) else i for i in (1, 2, 3))
        _, last, (rows,) = print_native([clause], decorated)
        for anchor in (0, 1):
            coordinate_values = []
            for raw in range(8):
                u, v, w = [((raw ^ neg) >> j) & 1 for j in range(3)]
                bits = [(raw >> j) & 1 for j in range(3)] + [anchor]
                for end, triangle in zip((u, u | v, 1), (1, 1-u, 0)):
                    bits.extend((anchor ^ end, 1, 1))
                    if decorated:
                        bits.append(anchor ^ triangle)
                bits.append(0)
                assert len(bits) == last
                loss = sum(all(bits[abs(lit)-1] == (lit < 0) for lit in row) for row in rows)
                assert loss == int(not (u or v or w))
                coordinate_values.append(bits)
                terms += len(rows)
            # A real multilinear Boolean function on three bits is quadratic
            # exactly when its third finite difference vanishes.
            assert all(sum((-1)**raw.bit_count() * values[i]
                           for raw, values in enumerate(coordinate_values)) == 0
                       for i in range(last))
    return terms


def bounds():
    tail = F(1, 1 << 123)
    radius = F(2, 76*497*8480) + tail/76 + 8192*T
    blind_margin = (F(3, 32) - F(2, 497))/(100*39920) - tail/76 - 8192*T
    assert radius < F(1, 1 << 27) and blind_margin > F(1, 1 << 26)
    assert F(232, 1025*100*39920) > F(1, 1 << 25)
    raw_exponent = 40 + F(139720, 1 << 20) - 242*F(11, 64)
    private_exponent = 2*159680*8192*(1 << 160)*T - F(160, 64)
    assert raw_exponent < -1 and private_exponent < -2
    return float(radius), float(blind_margin), float(raw_exponent), float(private_exponent)


def matched_intervals():
    yes, no = (full_layout(case) for case in (True, False))
    assert yes == no
    (m, gates, s, _, _), _, _ = yes
    old_min = [min(old_loss(old_formula(case), x) for x in range(16)) for case in (True, False)]
    assert old_min == [0, 2]
    reports = []
    for a in (19, 25):
        n = 4*a*s
        cut = F(4*gates, n) + F(3*m, 32*n)
        sides = []
        for v in old_min:
            low = F(4*gates+2*v, n)
            high = low + 2*(m+F(4*v, 3))/(497*n) + F(1, (1<<123)*4*a) + 8192*T
            assert high-low < F(1, 1<<27)
            sides.append((low, high))
        assert sides[0][1] + F(1, 1<<26) < cut < sides[1][0] - F(1, 1<<26)
        reports.append((n, tuple((float(lo), float(hi)) for lo, hi in sides)))
    return (m, gates, s), reports


if __name__ == "__main__":
    for decorated in (False, True):
        tables, atoms, breaks = private_tables(decorated)
        print("Private words, marked-row derivatives, quartet laws, section rows:",
              atoms, breaks, quartet_table(tables), section(decorated))
    print("Uniform radius, decision margin, base-two tail exponents:", bounds())
    print("Matched old layout and certified anonymous mean intervals:", matched_intervals())
