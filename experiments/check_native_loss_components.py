"""Connected literal tests for uniform completion, greedy pins and exact loss draws."""

from collections import Counter
from fractions import Fraction
from itertools import permutations, product
from random import Random

from check_affine_xor_path_evidence import direct_loss, encode
from check_residual_loss_after_xor_extraction import assignment
from residual_loss_after_xor_extraction import PacketSystem, extract_packets, round_loss, walsh_eighths
from sampling_separable_native_loss import NativeLossCounts
from signed_pair_summaries_on_affine_sat import clauses_for


def seven(scope):
    return [tuple(-v if x >> j & 1 else v for j, v in enumerate(scope)) for x in range(1, 8)]


def two_bit_cells(n, degree_eight=False):
    rows = []
    for i in range(n):
        a, b, c = (3*i+j for j in (1, 2, 3))
        next_a, next_b, next_c = (3*((i+1) % n)+j for j in (1, 2, 3))
        rows.extend(seven((a, b, c)))
        if degree_eight:
            rows.append((-a, -b, next_c))
        else:
            # On even parity, both pairs below specify (a,b,c) = (0,1,1).
            for sign in (-1, 1):
                rows.extend([(-b, -c, sign*next_a), (a, -c, sign*next_b)])
    return rows


def three_bit_cells(n):
    rows = []
    for i in range(n):
        head = 7*i + 1
        inputs = [head+j for j in (1, 2, 3)]
        next_inputs = [7*((i+1) % n)+j for j in (2, 3, 4)]
        rows.extend(clauses_for([inputs], 0))
        for j, v in enumerate(inputs):
            rows.extend(seven((head, v, head+4+j)))
            for neighbor in next_inputs:
                rows.extend([(head, -v, neighbor), (head, -v, -neighbor)])
    return rows


def scrambled(rows, rng):
    variables = sorted({abs(lit) for row in rows for lit in row})
    labels = rng.sample(variables, len(variables))
    mapping = {v: label*rng.choice((-1, 1)) for v, label in zip(variables, labels)}
    result = [tuple(mapping[abs(lit)]*(1 if lit > 0 else -1) for lit in rng.sample(row, 3))
              for row in rows]
    rng.shuffle(result)
    return result


def power_histogram(cell, n):
    result = {0: 1}
    for _ in range(n):
        counts = Counter()
        for i, ni in result.items():
            for j, nj in cell.items():
                counts[i+j] += ni*nj
        result = counts
    return dict(result)


def connected(rows):
    neighbors = {}
    for row in rows:
        ids = set(map(abs, row))
        for v in ids:
            neighbors.setdefault(v, set()).update(ids)
    seen = {next(iter(neighbors))}
    todo = list(seen)
    while todo:
        outside = neighbors[todo.pop()] - seen
        todo.extend(outside)
        seen.update(outside)
    return len(seen) == len(neighbors)


def cycle_histogram(n):
    pairs = list(product((0, 1), repeat=2))
    counts = Counter()
    for first in pairs:
        paths = {(first, 0): 1}
        for edge in range(n):
            extended = Counter()
            for (pair, k), multiplicity in paths.items():
                for other in ([first] if edge == n-1 else pairs):
                    link = pair == (1, 1) and other[0] == other[1]
                    extended[other, k + any(pair) + link] += multiplicity
            paths = extended
        for (_, cost), multiplicity in paths.items():
            counts[cost] += multiplicity
    return counts


def check_degree_eight():
    cases = 0
    for n in (3, 4, 5):
        rows = two_bit_cells(n, degree_eight=True)
        assert connected(rows) and len(set(rows)) == len(rows) == 8*n
        assert set(Counter(abs(lit) for row in rows for lit in row).values()) == {8}
        system = extract_packets(rows)
        dimension, forms = system.coordinates()
        assert dimension == 2*n and len(system.covered) == 4*n
        histogram = Counter()
        for u in range(1 << dimension):
            word = assignment(forms, u)
            pairs = [(word[3*i+1], word[3*i+2]) for i in range(n)]
            literal = sum(any(pair) for pair in pairs)
            links = sum(pair == (1, 1) and word[3*((i+1) % n)+3] == 0
                        for i, pair in enumerate(pairs))
            assert direct_loss(rows, word) == literal+links
            histogram[literal+links] += 1
            cases += 1
        assert histogram == cycle_histogram(n)
    return cases


def check_component_families():
    rng = Random(471990)
    checked = draws = native_atoms = 0
    for constructor, cell, dimension, raw_size, degree in (
        (two_bit_cells, {0: 1, 1: 2, 3: 1}, 2, 3, 11),
        (three_bit_cells, {0: 1, 3: 4, 8: 3}, 3, 7, 39),
    ):
        for n in (2, 3, 16, 48):
            rows = constructor(n)
            assert len(set(rows)) == len(rows) and connected(rows)
            assert max(Counter(abs(lit) for row in rows for lit in row).values()) == degree
            for original_order in (True, False):
                printed = rows if original_order else scrambled(rows, rng)
                sys = extract_packets(printed)
                dim, forms = sys.coordinates()
                assert dim == dimension*n
                law = NativeLossCounts(sys, rank_limit=dimension)
                assert [len(basis) for basis, _ in law.blocks] == [dimension]*n
                assert law.histogram() == power_histogram(cell, n)
                cutoff = Fraction(len(rows), 16)
                if n <= 3:
                    brute = Counter(direct_loss(printed, assignment(forms, u)) for u in range(1 << dim))
                    assert brute == law.histogram()
                    checked += 1 << dim
                if dimension == 2 and original_order:
                    word, trace = round_loss(sys, sys.variables)
                    assert direct_loss(printed, word) == trace[-1] == n >= cutoff
                word, trace = round_loss(sys)
                expected = 0 if dimension == 2 else 3*n
                assert trace[-1] == direct_loss(printed, word) == expected
                for _ in range(3):
                    word = law.draw_below(cutoff, rng)
                    assert direct_loss(printed, word) < cutoff
                    word = law.draw_below(1, rng)
                    assert direct_loss(printed, word) == 0
                    draws += 2

                # Use all old assignments to reconstruct the positive homogeneous reference.
                full = PacketSystem(sys.variables, (), frozenset(), tuple(printed))
                raw = NativeLossCounts(full, rank_limit=raw_size)
                assert raw.minimum == 0 and sum(raw.histogram().values()) == 1 << (raw_size*n)
                if n == 2:
                    dim0, forms0 = full.coordinates()
                    brute = Counter(direct_loss(printed, assignment(forms0, v)) for v in range(1 << dim0))
                    assert brute == raw.histogram()
                    native_atoms += 1 << dim0
                for odds in (Fraction(1, 5), Fraction(1, 2**356)):
                    if n <= 3:
                        assert raw.thermal_mass(odds) == sum(count*odds**v for v, count in raw.histogram().items())
                    word = raw.draw_thermal(odds, rng)
                    assert encode(printed, word).bit_count() == 3*len(printed)+4*direct_loss(printed, word)
                    draws += 1

    assert Fraction(17,32)**16 * 2**11 < Fraction(86,100)**16
    p = (1 + 4*Fraction(3,4)**3 + 3*Fraction(3,4)**8)/8
    assert p == Fraction(195811,524288) and p**16 < Fraction(81,100)**16 * Fraction(3,4)**43
    return checked, native_atoms, draws


def check_greedy_partitions():
    checked = 0
    for values in product(range(4), repeat=4):
        for mask in (1, 2, 3):
            for sign in (0, 1):
                half = [x for x in range(4) if (x & mask).bit_count() % 2 == sign]
                best = min(sum(values[x] for x in pair) for pair in permutations(range(4), 2))
                if sum(values[x] for x in half) == best:
                    assert min(values[x] for x in half) == min(values)
                    checked += 1
    # Check that directions retain their absolute coefficients after an affine reparametrization.
    rows = three_bit_cells(2)
    sys = extract_packets(rows)
    _, forms = sys.coordinates()
    counts = Counter(abs(v) for m, v in walsh_eighths(sys.residual, forms).items() if m)
    assert counts == {12: 2, 8: 12}
    affine_maps = 0
    for x, y, z in permutations(range(1, 8), 3):
        if x ^ y == z:
            continue
        for offset in range(8):
            values = []
            for u in range(8):
                old = offset ^ sum(((d & u).bit_count() % 2) << j for j, d in enumerate((x, y, z)))
                values.append(3 if old & 1 else 8 if old else 0)
            halves = [[v for u, v in enumerate(values) if (u & direction).bit_count() % 2 == sign]
                      for direction in range(1, 8) for sign in (0, 1)]
            best = min(map(sum, halves))
            assert [h for h in halves if sum(h) == best] == [[3]*4]
            affine_maps += 1
    return checked, affine_maps


def check_unused_directions():
    rows = seven((1, 2, 3)) + [(1, 2, 3)]
    raw = PacketSystem((1, 2, 3), (), frozenset(), tuple(rows))
    constant = NativeLossCounts(raw)
    assert constant.histogram() == {1: 8} and constant.nullity == 3
    assert constant.thermal_mass(Fraction(1, 5)) == Fraction(8, 5)
    try:
        constant.draw_below(1, Random(0))
    except ValueError as error:
        assert "no word passes" in str(error)
    else:
        raise AssertionError("the cutoff is strict")
    half = [r for r in rows if r[0] > 0]
    model = NativeLossCounts(extract_packets(half))
    assert model.histogram() == {0: 4, 1: 4} and model.nullity == 2
    # Each free-coordinate lift must produce one of the four distinct perfect words.
    class Rng:
        def __init__(self, seed):
            self.seed = seed

        def randrange(self, stop):
            assert stop == 1
            return 0

        def getrandbits(self, dimension):
            assert dimension == 2
            return self.seed

    words = {tuple(model.draw_below(1, Rng(seed)).values()) for seed in range(4)}
    assert words == set(product([1], range(2), range(2)))


if __name__ == "__main__":
    check_unused_directions()
    print(f"{check_degree_eight():,} literal cycle words at maximum occurrence eight")
    a, b, c = check_component_families()
    print(f"{a:,} affine losses, {b:,} unrestricted literal losses, {c} exact conditional or thermal draws")
    halves, maps = check_greedy_partitions()
    print(f"{halves:,} minimizing halfspaces on two-bit tables and {maps:,} three-bit affine maps")
    for cell, m in (({0: 1, 1: 2, 3: 1}, 11), ({0: 1, 3: 4, 8: 3}, 43)):
        counts = power_histogram(cell, 128)
        p = Fraction(sum(c for j, c in counts.items() if 16*j < m*128), sum(counts.values()))
        print(f"128 cells, {m} clauses per cell, strict passing probability {float(p):.12g}")
