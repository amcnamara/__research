"""Exact all-ones-star braid controls at p=1/3 for signed couplings and a field."""

from collections import defaultdict
from fractions import Fraction
from itertools import product


class Braid:
    def __init__(self, wires):
        self.order = list(range(wires))
        self.phase = [w % 2 for w in self.order]
        self.events = []
        self.route(self.order[::-1])
        self.route(sorted(self.order))

    def cross(self, slot, face):
        a, b = self.order[slot:slot+2]
        self.events.append((a, b, face))
        self.order[slot:slot+2] = [b, a]
        if face == 0:
            self.phase[a] ^= 1
            self.phase[b] ^= 1

    def route(self, desired):
        for slot, wire in enumerate(desired):
            j = self.order.index(wire)
            while j > slot:
                self.cross(j-1, 1)
                j -= 1

    def admissible(self, a, b):
        return 1 ^ self.phase[a] ^ self.phase[b]

    def event(self, a, b, favored_a):
        favored_b = favored_a ^ self.admissible(a, b)
        first = [a, b] if (favored_a ^ self.phase[a]) == 1 else [b, a]
        self.route(first + [w for w in self.order if w not in first])
        self.cross(0, 0)
        self.route(sorted(self.order))
        return favored_b

    def interaction(self, a, b, target, spectator):
        toggle = self.admissible(a, b) != target
        if toggle:
            initial = self.event(a, spectator, 0)
        assert self.event(a, b, 0) == target
        assert self.event(a, b, 1) == 1 ^ target
        if toggle:
            assert self.event(a, spectator, 1) == initial ^ 1
        assert self.phase == [w % 2 for w in self.order]

    def field(self, reference, middle, anchor):
        first = self.event(reference, middle, 1)
        second = self.event(anchor, middle, 1)
        assert self.event(reference, middle, 1) == first ^ 1
        assert self.event(anchor, middle, 1) == second ^ 1
        assert self.phase == [w % 2 for w in self.order]


def local_table():
    table = {}
    for h, a, b in product(range(2), repeat=3):
        ports = (a, b, a^h, b^h)
        allowed = []
        for rim in product(range(2), repeat=4):
            if sum(rim) % 2 != h:
                continue
            if all((ports[i] ^ rim[i] ^ rim[i-1]) == 1 for i in range(4)):
                allowed.append(sum(rim))
        assert len(allowed) == 2
        # Denominator 64: four rim factors and the two incoming exterior edges.
        likelihood = sum(1 << (6-a-b-r) for r in allowed)
        table[h, a, b] = (likelihood, a + b + min(allowed))
    return table


def physical(braid, word, table):
    at = list(word)
    weight, energy = 1, 0
    for a, b, h in braid.events:
        w, e = table[h, at[a], at[b]]
        weight *= w
        energy += e
        at[a] ^= h
        at[b] ^= h
    assert at == list(word)
    return weight, energy


def native_control():
    # Logical bits are a=1 XOR ref, b=2 XOR ref, c=3 XOR ref; S=6-2*ANDpenalty.
    tests = [(0, 1, 1), (0, 2, 1), (0, 3, 0), (0, 3, 0), (1, 2, 1),
             (1, 3, 0), (1, 3, 0), (2, 3, 0), (2, 3, 0)]
    braid = Braid(9)
    for a, b, target in tests:
        braid.interaction(a, b, target, 4+a)
    braid.field(0, 7, 8)
    braid.field(0, 7, 8)
    table = local_table()
    total = defaultdict(int)
    best = {}
    for word in product(range(2), repeat=9):
        weight, energy = physical(braid, word, table)
        key = word[:4]
        total[key] += weight
        best[key] = min(best.get(key, energy), energy)
    ref_min = min(best.values())
    exact = {}
    for (ref, x, y, z), actual in total.items():
        a, b, c = x^ref, y^ref, z^ref
        penalty = a*b - 2*a*c - 2*b*c + 3*c
        s = sum((([ref, x, y, z][i] ^ [ref, x, y, z][j]) == t) for i, j, t in tests)
        assert s == 6 - 2*penalty
        assert best[ref, x, y, z] == ref_min+4*penalty
        expected = Fraction(17, 8)**(-2*penalty) * Fraction(17, 32)**(2*ref)
        exact[ref, x, y, z] = Fraction(actual) / expected
    assert len(set(exact.values())) == 1
    assert set(tuple(sorted((a, b))) for a, b, _ in braid.events) == \
        {(a, b) for a in range(9) for b in range(a+1, 9)}
    return len(braid.events), sum(1 for _, _, h in braid.events if not h), len(total), ref_min


if __name__ == "__main__":
    print("squares, even events, exact logical sectors, minimum weight", *native_control())
