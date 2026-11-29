"""Check simultaneous ordering bounds and literal sources where binary optimizers fail."""

from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import comb
from random import Random

from check_affine_xor_path_evidence import direct_loss
from check_frozen_cells_for_ordered_binary_projections import graph_checks
from check_paired_winding_at_native_junctions import minimum_word
from frozen_cells_for_ordered_binary_projections import bounded_exception_order, cyclic_cells
from near_optimal_binary_words_on_signed_sources import (
    best_order_for_word, cyclic_source, odd_truth_witness, source_losses, stitch_copies,
)
from two_literal_priorities_on_ordinary_covers import occurrences, priority_pairs


def word(mask, n):
    return {v + 1: mask >> v & 1 for v in range(n)}


def orientations():
    edges = tuple(combinations(range(5), 2))
    orders = tuple(permutations(range(5)))
    oriented = 0
    for graph in range(1 << len(edges)):
        selected = [e for i, e in enumerate(edges) if graph >> i & 1]
        seen = {}
        for order in orders:
            directions = tuple(order.index(v) < order.index(w) for v, w in selected)
            degrees = [0] * 5
            for (v, w), forward in zip(selected, directions):
                degrees[v if forward else w] += 1
            assert seen.setdefault(tuple(degrees), directions) == directions
        oriented += len(seen)
    return 1 << len(edges), oriented


def quantitative_bounds():
    L = 256
    assert 2 * (1 + 6 * L) * 2 ** (L // 8) * F(7, 8) ** L < F(1, 32)
    signs = (1, 2, 4, 7)
    biased = (F(5, 18), F(5, 18), F(5, 18), F(1, 6))
    comparisons = 0
    for dropped in range(3):
        pair = 7 ^ (1 << dropped)
        for x in range(8):
            delta = {}
            binary = 0
            for forbidden, p in zip(signs, biased):
                loss = int((x ^ forbidden) & pair == 0)
                binary += loss
                diff = loss - int(forbidden == 7)
                delta[diff] = delta.get(diff, 0) + p
            assert binary == 1
            if x & pair == pair:
                assert delta == {0: 1}
            else:
                assert delta == {-1: F(1, 6), 0: F(5, 9), 1: F(5, 18)}
                assert sum(p * F(3, 4) ** j for j, p in delta.items()) == F(71, 72)
            comparisons += 1
    assert F(1, 72) - F(1, 3 * 64) > F(1, 128)
    L = 2 ** 25
    assert 2 * (1 + 6 * L) < 2 ** 29 and F(L, 128 * 8192) == 32
    assert F(L, 8 * 64 ** 2) > 1 and F(1, 6) - F(5, 32) == F(1, 96)
    assert F(5, 32) - F(3, 64) - F(3, 192) == F(3, 32)
    assert (F(1, 2 ** 24) + F(2, 2 ** 28)) * 2 ** 19 < F(1, 16)
    assert F(15, 16) * F(7, 64) - F(1, 2 ** 28) - F(3, 512) > F(3, 32)
    assert 2 * (F(1, 8) - F(3, 32) - F(3, 192)) ** 2 / 9 == F(1, 18432)
    samples = 0
    for n in range(2, 51):
        for w in range(1, n + 1):
            moment = sum(F(comb(w, j) * comb(n - w, w - j), comb(n, w) * 2 ** j)
                         for j in range(max(0, 2 * w - n), w + 1))
            assert moment <= (1 - F(w, 2 * n)) ** w
            samples += 1
    return comparisons, samples


def score_profile_bounds():
    row_expectations = 0
    for n in (2, 3, 4):
        perms = tuple(permutations(range(n)))
        for k in range(n + 1):
            total = 0
            for pi, sigma in product(perms, repeat=2):
                for i in range(n):
                    ones = (i < k) + (pi[i] < k) + (sigma[i] < k)
                    total += (0, 5, 0, 3)[ones]
                    row_expectations += 1
            p = F(k, n)
            expected = p ** 3 / 6 + 5 * p * (1 - p) ** 2 / 6
            assert F(total, 18 * n * len(perms) ** 2) == expected
            assert expected - F(27, 250) == (p - F(1, 5)) * ((p - F(11, 15)) ** 2 + F(1, 450))
    L = 2 ** 25
    assert F(2 * L, 9 * 256 ** 2) > 100 and F(L, 2 * 512 ** 2) == 64
    assert F(27, 250) - F(1, 256) > F(13, 128) > F(3, 32) + F(3, 512)
    margin = (1 - F(3, 10) - F(21, 32)) / 9 - F(2, 512)
    assert margin == F(11, 11520) and margin > F(2, 4096) + F(4, 2 ** 28)
    assert F(63, 64) * F(13, 128) - F(1, 2 ** 28) - F(3, 512) > F(3, 32)
    assert F(2 * 4096, 2 ** 24) < F(1, 128)
    sizes = range(320, 1921, 320)
    for n in sizes:
        smaller = sum(comb(n, k) for k in range(n // 5 + 1))
        larger = sum(comb(n, k) for k in range(7 * n // 32 + 1))
        assert smaller * F(11, 4) ** (n // 64) < larger
    return row_expectations, len(sizes), margin


def exact_order_controls(rng):
    comparisons = 0
    for n in (3, 4, 5):
        for _ in range(3):
            rows = [tuple(v * rng.choice((-1, 1)) for v in scope)
                    for scope in combinations(range(1, n + 1), 3)]
            rows.extend((rows[0], rows[-1]))
            pairs = [priority_pairs(rows, order) for order in permutations(range(1, n + 1))]
            losses = source_losses(rows)
            for x, raw in enumerate(losses):
                bits = word(x, n)
                assert raw == direct_loss(rows, bits)
                best, order = best_order_for_word(rows, bits)
                assert best == min(direct_loss(p, bits) for p in pairs)
                assert best == direct_loss(priority_pairs(rows, order), bits)
                forward, backward = priority_pairs(rows, order), priority_pairs(rows, order[::-1])
                assert raw == sum(direct_loss((a,), bits) and direct_loss((b,), bits)
                                  for a, b in zip(forward, backward))
                comparisons += len(pairs)
    assert odd_truth_witness(((1, 2, 3), (1, 2, -3))) is None
    return comparisons


def fano_control():
    scopes = [tuple(1 + (i + d) % 7 for d in (0, 1, 3)) for i in range(7)]
    patterns = (1, 2, 4, 7)
    def expanded(repeats):
        return [tuple(-v if pattern >> j & 1 else v for j, v in enumerate(scope))
                for scope in scopes for pattern, count in zip(patterns, repeats) for _ in range(count)]
    biased = expanded((5, 5, 5, 3))
    uniform = expanded((1, 1, 1, 1))
    assert len({tuple(sorted(p)) for scope in scopes for p in combinations(scope, 2)}) == 21
    cases = 0
    for j, order in enumerate(permutations(range(1, 8))):
        retained = priority_pairs(scopes, order)
        masks = [sum(1 << (v - 1) for v in pair) for pair in retained]
        losses = [21 + 2 * sum(mask & x != mask for mask in masks) for x in range(128)]
        optimum = min(losses)
        minimizers = [x for x, cost in enumerate(losses) if cost == optimum]
        assert minimizers == [127 ^ (1 << (order[0] - 1)), 127]
        if j % 503 == 0:
            b, u = priority_pairs(biased, order), priority_pairs(uniform, order)
            for x in range(128):
                assert direct_loss(b, word(x, 7)) == losses[x]
                assert direct_loss(u, word(x, 7)) == 7
            assert [direct_loss(biased, word(x, 7)) for x in minimizers] == [12, 21]
        cases += len(losses)
    assert 12 * 32 > 3 * len(biased)
    return cases


def cyclic_examples(rng):
    results = []
    printed = 0
    for n, decoy, total_passing, floor in ((13, 52, 14, 58), (17, 119, 154, 132)):
        rows = cyclic_source(n)
        assert set(occurrences(rows).values()) == {comb(n - 1, 2)}
        assert len({tuple(sorted(map(abs, r))) for r in rows}) == len(rows) == comb(n, 3)
        losses = source_losses(rows)
        assert losses[0] == 0 and losses[-1] == decoy
        assert sum(losses) == len(rows) * 2 ** (n - 3)
        assert sum(32 * v < 3 * len(rows) for v in losses) == total_passing
        mask = (1 << n) - 1
        passing = set()
        records = []
        for x, raw in enumerate(losses):
            if 32 * raw >= 3 * len(rows) or x in passing:
                continue
            orbit = {((x << d) | (x >> (n - d))) & mask for d in range(n)}
            assert not passing.intersection(orbit) and all(losses[y] == raw for y in orbit)
            passing.update(orbit)
            bits = word(x, n)
            assert direct_loss(rows, bits) == raw
            best, order = best_order_for_word(rows, bits)
            assert direct_loss(priority_pairs(rows, order), bits) == best
            assert direct_loss(priority_pairs(rows, order), word(mask, n)) == decoy
            records.append((x, raw, best))
            for decorated in (False, True):
                printed += minimum_word(rows, bits, decorated)
        assert len(passing) == total_passing and min(r[2] for r in records) == floor
        gauge = {v: rng.choice((-1, 1)) * label for v, label in
                 zip(sorted(occurrences(rows)), rng.sample(range(2, 4 * n + 2), n))}
        rotated = [tuple(gauge[abs(v)] * (1 if v > 0 else -1) for v in reversed(row))
                   for row in reversed(rows)]
        witness = odd_truth_witness(rotated)
        assert direct_loss(rotated, witness) == 0
        for decorated in (False, True):
            printed += minimum_word(rotated, witness, decorated)
            printed += minimum_word(rows, word(mask, n), decorated)
        results.append((n, len(rows), decoy, len(passing), records))
    return results, printed


def stitched_controls(rng):
    base = cyclic_cells(1)
    bits = dict.fromkeys(occurrences(base), 0)
    order, _ = bounded_exception_order(base, bits, 8, 1)
    assert direct_loss(priority_pairs(base, order), bits) == 8 < 3 * len(base) / 32
    checks = 0
    for copies in (1, 2, 4):
        rows = stitch_copies(base, copies)
        separate = [tuple((1 if v > 0 else -1) * (31 * b + abs(v)) for v in row)
                    for b in range(copies) for row in base]
        assert graph_checks(rows, 15) == 6
        assert direct_loss(rows, odd_truth_witness(rows)) == 0
        assert sum(r != s for r, s in zip(rows, separate)) == (copies if copies > 1 else 0)
        names = sorted(occurrences(rows))
        for _ in range(64):
            bits = {v: rng.randrange(2) for v in names}
            order = rng.sample(names, len(names))
            assert abs(direct_loss(rows, bits) - direct_loss(separate, bits)) <= copies
            a, b = priority_pairs(rows, order), priority_pairs(separate, order)
            assert abs(direct_loss(a, bits) - direct_loss(b, bits)) <= copies
            checks += 1
    return checks


if __name__ == "__main__":
    rng = Random(72934)
    print("labeled graphs and distinct acyclic orientations", orientations(), flush=True)
    print("signed pair comparisons and hypergeometric moments", quantitative_bounds(), flush=True)
    print("permutation/sign expectations, ball comparisons and score margin", score_profile_bounds(), flush=True)
    print("order/word controls and Fano scores", exact_order_controls(rng), fano_control(), flush=True)
    print("regular stitch comparisons", stitched_controls(rng), flush=True)
    print("cyclic passing orbits (word, raw, best binary) and printed rows", cyclic_examples(rng), flush=True)
