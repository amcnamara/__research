"""Propose one cut on the full assignment cube from a proper 3-CNF alone.

The independent support is certified by local functional dependencies.
A shear on the first four positions can save a bit even compared with
arbitrary linear projections of that table. On failure use fair parity.
"""
from collections import defaultdict, deque
from dataclasses import dataclass
from functools import lru_cache
from itertools import combinations
from random import Random

from adding_a_local_correction_to_a_public_parity import Cut, read_cut
from forced_public_choices_in_two_activation_halves import ternary
from recovering_a_witness_from_an_unsigned_public_duration import ok, parity_gate


def parse(n, clauses):
    """Group clauses by support. Masks use zero-based bit positions."""
    if n < 3:
        raise ValueError("too few names")
    tables = defaultdict(lambda: 255)
    for row in clauses:
        scope = tuple(sorted(abs(i)-1 for i in row))
        if len(set(scope)) != 3 or len(scope) != 3 or not 0 <= scope[0] <= scope[-1] < n:
            raise ValueError("a proper ternary clause was required")
        bad = sum(1 << j for j, i in enumerate(scope) if -i-1 in row)
        tables[scope] &= ~(1 << bad)
    return tables


@lru_cache(None)
def determined(table, known):
    """The positions forced to agree whenever the known ones agree."""
    possible = [v for v in range(8) if table >> v & 1]
    equal = 7
    for a, b in combinations(possible, 2):
        if not (a ^ b) & known:
            equal &= ~(a ^ b)
    return equal


def restrict(word, names):
    return sum((word >> i & 1) << j for j, i in enumerate(names))


def row_values(head, tables):
    small = [(s, table) for s, table in tables.items() if s[-1] < head]
    return tuple(v for v in range(1 << head)
                 if all(table >> restrict(v, s) & 1 for s, table in small))


def shear(v, edge):
    if edge is None:
        return v
    i, j, t = edge
    return v ^ ((v >> i & v >> j & 1) << t)


@lru_cache(None)
def small_key(head, values):
    """Shortest projection in this list. Try the identity first at each width."""
    edges = [None] + [(i, j, t) for i, j in combinations(range(head), 2)
                      for t in range(head) if t not in (i, j)]
    for b in range((len(values)-1).bit_length(), head+1):
        for edge in edges:
            differences = {shear(x, edge) ^ shear(y, edge)
                           for x, y in combinations(values, 2)}
            for masks in combinations(range(1, 1 << head), b):
                if all(any((a & v).bit_count() & 1 for a in masks) for v in differences):
                    return edge, masks
    raise AssertionError("identity is always available")


@dataclass(frozen=True)
class Key:
    n: int
    edge: tuple | None
    head_masks: tuple
    seeds: tuple

    def width(self):
        return len(self.head_masks) + len(self.seeds)

    def value(self, w):
        v = shear(w, self.edge)
        small = sum(((v & a).bit_count() & 1) << j for j, a in enumerate(self.head_masks))
        return small | (restrict(w, self.seeds) << len(self.head_masks))

    def combine(self, mask):
        assert 0 <= mask < 1 << self.width()
        a = 0
        for j, r in enumerate(self.head_masks):
            if mask >> j & 1:
                a ^= r
        for j, i in enumerate(self.seeds, start=len(self.head_masks)):
            if mask >> j & 1:
                a ^= 1 << i
        if self.edge is not None:
            i, j, t = self.edge
            if a >> t & 1:
                return Cut(a, (i, j), 8)
        return Cut(a, (), 0)

    def draw(self, rng):
        """Bounded tape. Even the zero direction is charged."""
        a = rng.getrandbits(self.width())
        if a:
            return self.combine(a)
        return Cut(rng.getrandbits(self.n), (), 0)


def proposal(n, clauses):
    """No tables other than the supplied clauses. A key of any width is legal."""
    tables = parse(n, clauses)
    head = min(n, 4)
    values = row_values(head, tables)
    if not values or 0 in tables.values():
        return Key(n, None, (), ())
    edge, head_masks = small_key(head, values)
    scopes = defaultdict(list)
    for s in tables:
        for i in s:
            scopes[i].append(s)
    known = set(range(head))
    seeds = []
    pending = deque(tables)
    for i in range(head, n+1):
        while pending:
            s = pending.popleft()
            seen = sum(1 << j for j, v in enumerate(s) if v in known)
            eq = determined(tables[s], seen)
            for j, v in enumerate(s):
                if eq >> j & 1 and v not in known:
                    known.add(v)
                    pending.extend(scopes[v])
        if i < n and i not in known:
            seeds.append(i)
            known.add(i)
            pending.extend(scopes[i])
    assert len(known) == n
    return Key(n, edge, head_masks, tuple(seeds))


# The remaining functions are tests. No target pair enters proposal().
HEAD = (0, 1, 2, 3, 4, 5, 8, 14)


def encode_projection(names, values):
    for js in combinations(range(len(names)), 3):
        good = {restrict(v, js) for v in values}
        for x in set(range(8)) - good:
            yield tuple((-1 if x >> i & 1 else 1) * names[j] for i, j in enumerate(js))


def example(pair, n):
    assert n >= 8
    clauses = set(encode_projection((1, 2, 3, 4), HEAD))
    for i in range(1, 5):
        clauses.update(ternary((i, -i-4), n))
        clauses.update(ternary((-i, i+4), n))
    clauses.update(encode_projection((5, 6, 7, 8), pair))
    for i in range(9, n+1):
        clauses.update(parity_gate((i-4, i-1, i), i & 1, n))
    return tuple(sorted(clauses))


def complete(w, n):
    w |= w << 4
    for i in range(9, n+1):
        w |= (((w >> (i-5)) ^ (w >> (i-2)) ^ i) & 1) << (i-1)
    return w


def main():
    rng = Random(306)
    assert {x ^ y for x, y in combinations(HEAD, 2)} == set(range(1, 16))
    reference = None
    dummy = true = 0
    for pair in combinations(HEAD, 2):
        for n in (8, 71, 1025):
            clauses = example(pair, n)
            assert row_values(4, parse(n, clauses)) == HEAD
            if n == 8:
                assert [w for w in range(256) if ok(clauses, w)] == [complete(v, n) for v in pair]
            words = [complete(v, n) for v in HEAD if ok(clauses, complete(v, n))]
            assert words == [complete(v, n) for v in pair]
            true += len(words)
            rng_order = list(clauses)
            rng.shuffle(rng_order)
            key = proposal(n, rng_order)
            current = key.edge, key.head_masks
            if reference is None:
                reference = current
            assert current == reference and key.width() == 3 and key.edge
            assert len({key.value(x) for x in HEAD}) == 8
            hits = 0
            for mask in range(8):
                p = key.combine(mask)
                hits += p(words[0]) ^ p(words[1])
                if n == 8:
                    implicit = read_cut(p, n, 2)
                    for w in range(256):
                        assert implicit(w) == p(w) == ((mask & key.value(w)).bit_count() & 1)
                        dummy += 1
            assert hits == 4
            assert len(key.draw(rng).nonlinear) <= 2
    print("shear and masks", reference, "verified words", true, "dummy comparisons", dummy)
    print("28 hidden pairs, linear ceiling on first four 8/15, paid one draw 9/16")


if __name__ == "__main__":
    main()
