"""Finite mixed-completion controls for the lost third terminal address."""

import hashlib
from collections import Counter
from fractions import Fraction
from itertools import combinations, product

from recovering_three_terminal_addresses_from_fresh_oracle_rows import (
    FreshRowReader, ResetTree, encode, relevant_labels,
)


def check_membership():
    count = max_calls = 0
    for length in range(6):
        universe = range(1 << length)
        for arity in (1, 3):
            for leaves in combinations(universe, arity):
                calls = 0

                def query(predicate):
                    nonlocal calls
                    calls += 1
                    return int(2 * sum(predicate(y) for y in leaves) > arity)

                assert relevant_labels(length, query) == leaves
                max_calls = max(max_calls, calls)
                count += 1
    print("succinct color membership", count, "dictators and majorities; max calls", max_calls)


def mixed_tree(depth, split, leak=None):
    """Four physical labels per level and two genuine route bits per prefix."""
    def transition(prefix, row):
        regular = row & 1
        if len(prefix) == leak:
            return {regular: Fraction(2, 3), 2 + (row >> 1): Fraction(1, 3)}
        if len(prefix) == split and (leak is None or prefix[leak] < 2) and row & 2:
            if leak is None:
                return {regular: Fraction(1, 3), 2: Fraction(1, 3), 3: Fraction(1, 3)}
            return {regular: Fraction(1, 2), 2 + regular: Fraction(1, 2)}
        return {regular: Fraction(1)}

    return ResetTree(depth, 2, 2, transition)


def true_active(law):
    assert sum(law.values()) == 1
    heavy = [p for p, mass in law.items() if 3 * mass >= 2]
    if heavy:
        assert len(heavy) == 1
        return tuple(heavy)
    assert len(law) == 3 and set(law.values()) == {Fraction(1, 3)}
    return tuple(sorted(law))


def audit(tree, row, data_word):
    law = tree.prefix_law(tree.depth, row)
    expected = true_active(law)
    calls = []

    def read(prefix, bit):
        calls.append((prefix, bit))
        return (row(prefix) >> bit) & 1

    def data(prefix):
        return (data_word >> encode(prefix, tree.digit_bits)) & 1

    terminal = []

    def read_data(prefix):
        terminal.append(prefix)
        return data(prefix)

    result = FreshRowReader(tree, read).run(read_data)
    prob = sum((mass for p, mass in law.items() if data(p)), Fraction(0))
    assert result.prefixes == expected and tuple(terminal) == expected
    assert result.bit == int(3 * prob >= 2)
    assert result.routing_reads == len(calls) == len(set(calls))
    return result


def switching_controls():
    tree = mixed_tree(2, 1, 0)
    counts = Counter()
    maximum_queries = 0
    for packed in range(1 << 10):
        def row(prefix):
            site = 0 if not prefix else 1 + prefix[0]
            return (packed >> (2 * site)) & 3

        result = audit(tree, row, (packed * 193 + 71) & 65535)
        arity = len(result.prefixes)
        counts[arity] += 1
        assert result.revisited == (((),) if arity == 3 else ())
        maximum_queries = max(maximum_queries, result.routing_reads)
    assert counts == {1: 512, 3: 512}

    # The first root bit is zero, and the second chooses minority sibling 3
    # instead of 2. The row at the majority child chooses a genuine half split.
    def hostile(prefix):
        return 2 if prefix in ((), (0,)) else 0

    correct = ((0, 0), (0, 2), (3, 0))
    stale = ((0, 0), (0, 2), (2, 0))
    ones = {(0, 0), (3, 0)}
    data = sum(1 << encode(p, 2) for p in ones)
    fixed = audit(tree, hostile, data)
    assert fixed.prefixes == correct and fixed.bit == 1
    assert sum(p in ones for p in stale) == 1
    print("mixed two-level routings", dict(counts), "max genuine route reads",
          maximum_queries, "anchored/stale bits", fixed.bit, 0)

    direct = mixed_tree(2, 1)
    types = Counter()
    for packed in range(1 << 10):
        def row(prefix):
            return (packed >> (2 * (0 if not prefix else 1 + prefix[0]))) & 3

        result = audit(direct, row, (packed * 241 + 89) & 65535)
        assert not result.revisited
        types[len(result.prefixes)] += 1
    assert types == counts
    print("direct three-way split", dict(types), "no omitted ancestor")


def all_terminal_completions():
    # Compute the received relevant addresses once per routing. Verify the
    # induced truth function for every assignment to the actual support,
    # including the irrelevant but positive-mass late leaf in a dictator case.
    tree = mixed_tree(2, 1, 0)
    cases = 0
    for root in range(4):
        for rows in product(range(4), repeat=4):
            def row(prefix):
                return root if not prefix else rows[prefix[0]]

            law = tree.prefix_law(2, row)
            reader = FreshRowReader(tree, lambda p, i: (row(p) >> i) & 1)
            result = reader.addresses()
            leaves = sorted(set(law) | set(result))
            for selected in range(1 << len(leaves)):
                bits = {v: (selected >> i) & 1 for i, v in enumerate(leaves)}
                prob = sum((p for v, p in law.items() if bits[v]), Fraction(0))
                assert prob <= Fraction(1, 3) or prob >= Fraction(2, 3)
                assert (2 * sum(bits[v] for v in result) > len(result)) == (3 * prob >= 2)
                cases += 1
    print("all terminal choices on nonzero or returned sites", cases,
          "represent", 1024 * 65536, "complete binary tables")


def deeper_controls():
    class ExactRows:
        def __init__(self, seed):
            self.seed = seed
            self.cache = {}

        def __call__(self, prefix):
            if prefix not in self.cache:
                digest = hashlib.blake2s(bytes([self.seed, *prefix])).digest()
                self.cache[prefix] = digest[0] & 3
            return self.cache[prefix]

    records = Counter()
    highest_queries = highest_tests = 0
    for leak, split in ((0, 5), (2, 5), (4, 5), (3, 7)):
        tree = mixed_tree(9, split, leak)
        for seed in range(8):
            row = ExactRows(seed)
            calls = []
            data = lambda p: sum(p) % 2

            def read_data(p):
                calls.append(p)
                return data(p)

            result = FreshRowReader(tree, lambda p, i: row(p) >> i & 1).run(read_data)
            law = tree.prefix_law(9, row)
            assert result.prefixes == true_active(law) == tuple(calls)
            assert result.bit == int(3 * sum(w * data(p) for p, w in law.items()) >= 2)
            if result.revisited:
                assert len(result.revisited[0]) == leak
            records[(leak, split, len(result.prefixes))] += 1
            highest_queries = max(highest_queries, result.routing_reads)
            highest_tests = max(highest_tests, result.predicate_calls)
    print("nine-level routes", sum(records.values()), "up to", highest_queries,
          "true cell reads and", highest_tests, "finite membership tests")


def shared_row_counterexample():
    # A shared bit can move which ancestor leaks precisely 1/3.
    rows = {}
    for early, late in product((0, 1), repeat=2):
        first = Fraction(2, 3) if early == 0 else Fraction(1)
        second = Fraction(2, 3) if late == 1 else Fraction(1)
        enter = first * second
        atoms = [enter / 2, enter / 2, 1 - first, first * (1 - second)]
        assert sum(atoms) == 1
        outcomes = {sum(p for i, p in enumerate(atoms) if mask >> i & 1)
                    for mask in range(16)}
        rows[early, late] = enter
        if early == late:
            assert set(atoms) == {0, Fraction(1, 3)}
            assert not any(Fraction(1, 3) < p < Fraction(2, 3) for p in outcomes)
        else:
            assert any(Fraction(1, 3) < p < Fraction(2, 3) for p in outcomes)
    assert rows[0, 1] == Fraction(4, 9) and rows[1, 0] == 1
    print("shared-bit moving divergence; independently split routings admit 4/9 and 1/2")


if __name__ == "__main__":
    check_membership()
    switching_controls()
    all_terminal_completions()
    deeper_controls()
    shared_row_counterexample()
