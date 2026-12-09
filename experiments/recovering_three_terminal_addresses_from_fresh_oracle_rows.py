"""Fresh-row reconstruction for a mixture of dictators and three-way majorities.

The finite backend enumerates a single local row to compute its exact relevant
cells. The proof replaces that backend with a total base decision under P=BQP.
Only read_route and read_data inspect actual table entries.
"""

from collections import defaultdict
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations
from typing import Callable


Prefix = tuple[int, ...]


def encode(prefix, width):
    result = 0
    for digit in prefix:
        result = (result << width) | digit
    return result


def decode(label, width, depth):
    mask = (1 << width) - 1
    return tuple((label >> (width * j)) & mask for j in reversed(range(depth)))


def relevant_labels(length, query):
    """Learn the entire terminal decision from succinct subset predicates."""
    for first, second in combinations(range(length), 2):
        def color(word):
            return ((word >> first) & 1) | (2 * ((word >> second) & 1))

        if any(query(lambda w, c=c: color(w) == c) for c in range(4)):
            continue
        occupied = set()
        for pair in combinations(range(4), 2):
            if query(lambda w, pair=pair: color(w) in pair):
                occupied.update(pair)
        if len(occupied) != 3:
            raise ValueError("the predicates do not encode a three-point majority")
        words = []
        for target in sorted(occupied):
            anchor = min(occupied - {target})
            word = 0
            for j in range(length):
                word |= query(lambda w: color(w) == anchor or
                              (color(w) == target and bool((w >> j) & 1))) << j
            words.append(word)
        return tuple(sorted(words))
    word = sum(query(lambda w, j=j: bool((w >> j) & 1)) << j for j in range(length))
    return (word,)


@dataclass(frozen=True)
class ResetTree:
    depth: int
    digit_bits: int
    row_bits: int
    transition: Callable[[Prefix, int], dict[int, Fraction]]

    def prefix_law(self, depth, row):
        law = {(): Fraction(1)}
        for _ in range(depth):
            following = defaultdict(Fraction)
            for prefix, mass in law.items():
                for digit, weight in self.transition(prefix, row(prefix)).items():
                    if weight:
                        following[prefix + (digit,)] += mass * weight
            law = dict(following)
        return law


@dataclass(frozen=True)
class Result:
    bit: int
    prefixes: tuple[Prefix, ...]
    revisited: tuple[Prefix, ...]
    predicate_calls: int
    routing_reads: int
    terminal_reads: int


class FreshRowReader:
    def __init__(self, tree, read_route):
        self.tree = tree
        self.read_route = read_route
        self.known = {}
        self.positive_rows = {}
        self.predicate_calls = 0
        self.revisited = []

    def hybrid_query(self, vertex, depth):
        """Finite exact substitute for the single unknown row compiler."""
        tree = self.tree
        laws = []
        for row in range(1 << tree.row_bits):
            laws.append(tree.prefix_law(
                depth, lambda p: row if p == vertex else self.positive_rows.get(p, 0)))

        def query(predicate):
            self.predicate_calls += 1
            values = []
            for law in laws:
                probability = sum((mass for p, mass in law.items() if predicate(p)),
                                  Fraction(0))
                if Fraction(1, 3) < probability < Fraction(2, 3):
                    raise ValueError("an independently completed oracle violated the gap")
                values.append(int(3 * probability >= 2))
            real = self.positive_rows.get(vertex, 0)
            for i in range(tree.row_bits):
                mask = 1 << i
                if any(values[j] != values[j ^ mask] for j in range(len(values))):
                    key = (vertex, i)
                    if key not in self.known:
                        self.known[key] = self.read_route(vertex, i)
                    real |= self.known[key] << i
            self.positive_rows[vertex] = real
            return values[real]

        return query

    def support(self, vertex, depth):
        bit_query = self.hybrid_query(vertex, depth)
        width = self.tree.digit_bits

        def encoded_query(predicate):
            return bit_query(lambda p: predicate(encode(p, width)))

        labels = relevant_labels(width * depth, encoded_query)
        return tuple(decode(word, width, depth) for word in labels)

    def extend(self, prefix, anchor):
        tree = self.tree
        while len(prefix) < tree.depth:
            depth = max(len(prefix) + 1, len(anchor))
            test = self.hybrid_query(prefix, depth)
            digit = 0
            for bit in range(tree.digit_bits):
                def selector(p):
                    return (p[:len(anchor)] == anchor or
                            (p[:len(prefix)] == prefix and (p[len(prefix)] >> bit) & 1))

                digit |= test(selector) << bit
            prefix += (digit,)
        return prefix

    def addresses(self):
        current = ()
        while len(current) < self.tree.depth:
            depth = len(current) + 1
            active = self.support(current, depth)
            inside = [p for p in active if p[:-1] == current]
            if len(active) == 1:
                if len(inside) != 1:
                    raise ValueError("the heavy child left its heavy prefix")
                current = inside[0]
                continue
            if len(inside) == 2:
                outside = next(p for p in active if p[:-1] != current)
                first = next(i for i, digit in enumerate(current) if outside[i] != digit)
                divergence = current[:first]
                self.revisited.append(divergence)
                revised = self.support(divergence, depth)
                if not set(inside).issubset(revised):
                    raise ValueError("an independently replaced row lost an anchor")
                third = next(p for p in revised if p not in inside)
                if third[:first] != divergence or third[first] == current[first]:
                    raise ValueError("the anchored divergence moved")
                inside.append(third[:first + 1])
            if len(inside) != 3:
                raise ValueError("the split does not supply three disjoint prefixes")
            # Keep the anchors at their acquired lengths. Extending a different
            # prefix cannot affect the anchored event's probability.
            return tuple(sorted(self.extend(p, inside[(i + 1) % 3])
                                for i, p in enumerate(inside)))
        return (current,)

    def run(self, read_data):
        prefixes = self.addresses()
        bit = int(2 * sum(read_data(p) for p in prefixes) > len(prefixes))
        return Result(bit, prefixes, tuple(self.revisited), self.predicate_calls,
                      len(self.known), len(prefixes))
