"""A direct response on the maximal and planted public inputs.
No slack values or graph edge roles are supplied to the reader.
"""

from collections import defaultdict
from itertools import combinations, product
from math import comb

from common_signs_after_a_conditional_cut_exposure import signed_rows
from visible_clauses_on_two_fixed_demand_matrices import Public
from weighted_cut_paths_in_a_planted_tseitin_test import bits, graph


class Probes:
    def __init__(self, p):
        self.kind = p.mask(t for t in p.clauses if tuple(map(abs, t)) == (1, 2, 3))
        self.bit = p.mask(t for t in p.clauses
                          if tuple(map(abs, t)) == (1, 2, 3) and t[0] == -1)
        self.rhs = p.mask(t for t in p.clauses if min(t) > 0)
        root = p.mask(t for t in p.clauses if min(t) == 1)
        self.fixed_a = self.kind ^ self.bit
        self.fixed_b = root ^ (self.kind if comb(p.n - 1, 2) % 2 == 0 else 0)

    def adaptive(self, active):
        # The chosen second probe may depend on the kind bit.
        m = self.bit if (self.kind & active).bit_count() % 2 else self.rhs
        return (active & m).bit_count() % 2

    def unsigned(self, active):
        # The two simultaneous answers must be zero and one.
        return int(not ((self.fixed_a & active).bit_count() % 2)
                   and (self.fixed_b & active).bit_count() % 2)


def exact_word(n, rows, mark):
    """Extra full scan for a witness, after choosing the bit.
    Accept only locally affine scopes. Row order and signs may vary.
    """
    groups = defaultdict(set)
    for c in rows:
        groups[tuple(map(abs, c))].add(tuple(int(t < 0) for t in c))
    equations = [(1, mark)]
    for ids, bad in groups.items():
        if len(bad) == 7:
            x, = set(product((0, 1), repeat=3)) - bad
            equations.extend((1 << (i - 1), v) for i, v in zip(ids, x, strict=True))
        elif len(bad) == 4 and len({sum(x) % 2 for x in bad}) == 1:
            equations.append((sum(1 << (i - 1) for i in ids), 1 - sum(next(iter(bad))) % 2))
        else:
            raise ValueError("not a singleton or affine triple")
    basis = {}
    for mask, a in equations:
        while mask:
            j = mask.bit_length() - 1
            if j not in basis:
                basis[j] = mask, a
                break
            m, b = basis[j]
            mask ^= m
            a ^= b
        if not mask and a:
            return None
    x = 0
    for j, (m, b) in sorted(basis.items()):
        x |= (b ^ ((m & x).bit_count() % 2)) << j
    return tuple((x >> j) & 1 for j in range(n))


def check(p, probes, active, expected, *, fixed):
    bit = probes.adaptive(active)
    assert bit == expected
    if fixed:
        assert probes.unsigned(active) == bit
    trial = p.trial(active, 0, bit)
    rows, pins = p.decode(trial)
    assert pins == {1: bit} and p.mask(rows) == active
    word = exact_word(p.n, rows, bit)
    assert word is not None and all(p.project(trial, word))
    assert all(any(word[abs(t)-1] == (t > 0) for t in r) for r in rows)
    assert exact_word(p.n, rows, 1 - bit) is None


def test(n, g):
    p = Public(n)
    probes = Probes(p)
    # In the maximal family each signed slot is absent at one triple value.
    maximum = {}
    for u in range(1 << n):
        m = p.mask(t for t in p.clauses
                   if any((u >> (abs(x) - 1)) & 1 == int(x > 0) for x in t))
        maximum[u] = m
        check(p, probes, m, u & 1, fixed=True)
    print("maximal", n, len(maximum))
    outcomes = 0
    failures = 0
    all_slots = [p.mask(t for t in p.clauses if set(map(abs, t)) == set(abc))
                 for abc in combinations(range(2, n+1), 3)]
    i = bits(g.stars[g.defect])[0]
    for flip, bit in product(range(1 << g.m), (0,1)):
        m = p.mask(signed_rows(g, flip, sibling=bit))
        check(p, probes, m, bit, fixed=flip == 0)
        o = p.mask(signed_rows(g, flip ^ (1 << i), sibling=bit ^ 1))
        assert m ^ o in all_slots
        failures += int(probes.unsigned(m) != bit)
        outcomes += 1
    assert failures == outcomes//2
    # XORs over eight maximal columns exactly reproduce the mask difference.
    for S in combinations(range(1, n), 3):
        target = p.mask(t for t in p.clauses if set(abs(x)-1 for x in t) == set(S))
        for bit in (0,1):
            v = 0
            for word in product((0,1), repeat=3):
                v ^= maximum[bit | sum(b << j for b, j in zip(word,S,strict=True))]
            assert v == target
    print("signed", n, outcomes, "fixed decoder failures", failures,
          "cube comparisons", 2*len(all_slots))


if __name__ == "__main__":
    test(8, graph(split=True))
