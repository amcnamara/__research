"""Read all 2,898 signed clauses with arbitrary private bits and score all fifteen copies."""

from collections import Counter
from itertools import combinations, permutations, product
from random import Random

import z3

from check_the_occurrences_and_words_of_the_signed_rainbow_reduction import complete_native
from compiling_cubic_exact_one_to_signed_rainbow_sat import regularize_five
from fixed_gauge_rainbow_sat_from_bounded_three_dimensional_matching import matching_image, regular_word
from five_use_sat_with_the_received_majority_rainbow_gauge import fixed_block


COLORS = range(3)
PAIRS = tuple(permutations(COLORS, 2))
LABELS = tuple(product(range(2), COLORS))
EDGES = tuple(combinations(range(4), 2))


def cost(rows, bits):
    return sum(not any(bits[abs(x)] == (x > 0) for x in row) for row in rows)


class CappedRows:
    """One possible failure per signed clause, with no conditions on its private variables."""

    def __init__(self, rows, budget):
        context = z3.Context()
        self.variables = [None] + [z3.Bool(f"p{i}", ctx=context) for i in range(1, 1 + max(
            abs(x) for row in rows for x in row))]
        self.solver = z3.SolverFor("QF_FD", ctx=context)
        fees = [z3.Bool(f"f{i}", ctx=context) for i in range(len(rows))]
        self.solver.add(*(z3.Or(*map(self.literal, row), fee)
                          for row, fee in zip(rows, fees, strict=True)))
        self.solver.add(z3.PbLe([(fee, 1) for fee in fees], budget))

    def literal(self, x):
        return self.variables[x] if x > 0 else z3.Not(self.variables[-x])

    def model(self, pins=()):
        result = self.solver.check(*map(self.literal, pins))
        if result == z3.unsat:
            return None
        assert result == z3.sat
        model = self.solver.model()
        return {v: int(z3.is_true(model.eval(bit, model_completion=True)))
                for v, bit in enumerate(self.variables) if v}


def bank_pins(position, bank, label):
    role, level = label
    start = 10 + 12 * position + 6 * bank
    return tuple((start+i) * (1 if pair[role] == level else -1)
                 for i, pair in enumerate(PAIRS) if pair[role] != (level+2) % 3)


def anchored_cost(a, b):
    if a[0] == b[0]:
        return 2 if a[1] == b[1] else 1
    return 0 if a[1] == b[1] else 2


def local_table():
    rows = fixed_block(2).rows
    assert len(rows) == 483
    solvers = [CappedRows(rows, cap) for cap in range(3)]
    # In a perfect block one coordinate is selected at one common level. Ask
    # the actual CNF for an assignment outside all six partial boundary codes.
    clean = solvers[0]
    clean.solver.push()
    for chosen, level in product(range(2), COLORS):
        pins = [p for j, bank in product(range(2), repeat=2)
                for p in bank_pins(j, bank, (int(chosen == j), level))]
        clean.solver.add(z3.Or(*[clean.literal(-p) for p in pins]))
    assert clean.model() is None
    clean.solver.pop()
    # A six-bit word fits at most one role/level. Check the full 64-word bank.
    code_sizes = Counter()
    for bits in product(range(2), repeat=6):
        fits = [a for a in LABELS if all(bits[abs(p)-10] == (p > 0) for p in bank_pins(0, 0, a))]
        assert len(fits) <= 1
        code_sizes.update(fits)
    assert code_sizes == {label: 4 for label in LABELS}

    histogram = Counter()
    for a, b, bank0, bank1 in product(LABELS, LABELS, range(2), range(2)):
        pins = bank_pins(0, bank0, a) + bank_pins(1, bank1, b)
        expected = anchored_cost(a, b)
        if expected:
            assert solvers[expected-1].model(pins) is None
        word = solvers[expected].model(pins)
        assert word is not None and cost(rows, word) == expected
        assert all(word[abs(p)] == (p > 0) for p in pins)
        histogram[expected] += 1
    assert histogram == {0: 24, 1: 48, 2: 72}
    print("anchored partial bank pairs, exact 0/1/2 costs", sorted(histogram.items()), flush=True)


def four_vertices():
    counts = Counter()
    for mask in range(64):
        good = [e for i, e in enumerate(EDGES) if mask >> i & 1]
        touched = {v for edge in good for v in edge}
        for labels in product(LABELS, repeat=4):
            if any(anchored_cost(labels[u], labels[v]) for u, v in good):
                continue
            bound = 0
            for u, v in EDGES:
                if (u, v) in good:
                    continue
                price = anchored_cost(labels[u], labels[v]) if {u, v} <= touched else 0
                bound += max(1, price)
            assert bound >= 4
            if bound == 4:
                assert len(good) == 4 and len(touched) == 4
                assert sorted(Counter(labels).values()) == [2, 2]
                bad = [e for e in EDGES if e not in good]
                assert len(set(bad[0]+bad[1])) == 4
            counts[bound] += 1
    assert counts[4] == 18
    print("all", 64 * len(LABELS)**4, "clean-set/label choices, equality choices", counts[4], flush=True)


def switched(rows, bits, seed):
    rng = Random(seed)
    names = sorted(bits)
    permuted = names.copy()
    rng.shuffle(permuted)
    rename = dict(zip(names, permuted, strict=True))
    flip = {v: rng.randrange(2) for v in names}
    records = [tuple(rename[abs(x)] * (-1 if (x < 0) ^ flip[abs(x)] else 1)
                     for x in reversed(row)) for row in rows]
    rng.shuffle(records)
    return records, {rename[v]: value ^ flip[v] for v, value in bits.items()}


def actual_prints():
    triples = tuple(t for t in product(range(2), repeat=3) if sum(t) % 2 == 0)
    image = matching_image(((0,1),)*3, triples)
    assert set(image.source) == set(EDGES)
    assert min(sum(sum(b[v] for v in e) != 1 for e in EDGES)
               for b in product(range(2), repeat=4)) == 2
    compact = tuple(image.rows())
    regular, copies = regularize_five(compact)
    assert (len(compact), len(regular), len(copies)) == (2898, 63900, 38340)
    # Monolithic checks have no old labels, selected roots or declared bad blocks.
    for cap in (2, 3):
        assert CappedRows(compact, cap).model() is None
        print("all compact clauses, unrestricted private bits, cap", cap, "UNSAT", flush=True)

    full, declared = regular_word(image, copies, (1, 1, 0, 0))
    names = sorted({abs(x) for row in compact for x in row})
    lifted = [{v: full[copies[v, sheet, rep]] for v in names}
              for sheet, rep in product(COLORS, range(5))]
    compact_costs = tuple(cost(compact, word) for word in lifted)
    assert compact_costs == (4,)*15 and declared == cost(regular, full) == 60
    assert cost(regular[15*len(compact):], full) == 0
    clone = {name: lifted[0][v] for (v, _, _), name in copies.items()}
    clone_padding = cost(regular[15*len(compact):], clone)
    assert clone_padding == 11180
    print("original weak costs", compact_costs, "regular", declared,
          "padding for fifteen identical copies", clone_padding, flush=True)

    for rows, bits, expected, seed in ((compact, lifted[0], 4, 63306), (regular, full, 60, 63066)):
        received, word = switched(rows, bits, seed)
        assert cost(received, word) == expected
        scores = [complete_native(received, word, decorated) for decorated in (False, True)]
        assert [(r[1], r[2]) for r in scores] == [(len(rows)*m, expected) for m in (19,25)]
        print("permuted switched literal native words", len(received), scores, flush=True)


if __name__ == "__main__":
    local_table()
    four_vertices()
    actual_prints()
