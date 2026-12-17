"""Check small dyadic expansions and a known layout of the genuine pair.

The reader uses a fixed numbering and slot order. No claim of recovering
the layout of arbitrary prints. Reuse r1875's reduced four-old-name test.
"""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import product
from random import Random

from measuring_a_majority_twice_on_the_signed_address import (
    OLD, A, circuit, instance, relabel, rename, change_bits, satisfied, bit,
)


def times(x, y):
    """Multiply GF(2) polynomials on disjoint variable sets."""
    t = set()
    for a, b in product(x, y):
        assert not a & b
        t.symmetric_difference_update((a | b,))
    return t


def forest(n, degree, levels, branch):
    """Return the generator up to degree, using expanded trees only.

    Bits in a monomial mask name its variables. Its cardinality gives
    its power of the interpolation parameter.
    """
    assert n > 0 and not n & (n - 1)
    assert levels >= 1 and branch >= 2
    seen = Counter()

    @cache
    def rec(i, w, d):
        if d == 0:
            return frozenset({0})
        if w == 1:
            return frozenset({0, 1 << i})
        q = d // branch
        depth = min(levels, w.bit_length() - 1)

        @cache
        def plans(a, length, h):
            # Each entry records which nodes are expanded (left and
            # right subplans), or an unexpanded leaf and its load flag.
            if h == 0:
                return ((False, ()), (True, ()))
            step = length // 2
            ret = [(False, ())]
            for p, r in product(
                plans(a, step, h - 1), plans(a + step, step, h - 1)
            ):
                ret.append((True, (p, r)))
            return tuple(ret)

        def evaluate(tree, a, length):
            heavy, children = tree
            if not heavy:
                return rec(a, length, q)
            if not children:
                seen["bottom"] += 1
                return rec(a, length, d) ^ rec(a, length, q)
            p, r = children
            z = length // 2
            f = times(evaluate(p, a, z), evaluate(r, a + z, z))
            if not p[0] and not r[0]:
                # Both children are light. Remove their union through q.
                seen["subtract"] += 1
                f.symmetric_difference_update(rec(a, length, q))
            return f

        def weight(tree):
            flag, children = tree
            return int(flag) + sum(weight(v) for v in children)

        out = set()
        for tree in plans(i, w, depth):
            if weight(tree) <= branch * (depth + 1):
                out.symmetric_difference_update(evaluate(tree, i, w))
        return frozenset(a for a in out if a.bit_count() <= d)

    answer = rec(0, n, degree)
    assert answer == {i for i in range(1 << n) if i.bit_count() <= degree}
    return len(answer), seen


def recover(y, n, chain, modulus):
    """Fixed thinning tape, a power-of-two modulus, no range advice."""
    assert len(chain) >= n.bit_length() and modulus & (modulus - 1) == 0
    live = (1 << n) - 1
    result = 0
    good = True
    for i, mask in enumerate(chain):
        child = live & mask
        obs = ((y ^ child) & live).bit_count()
        signed = obs - child.bit_count()
        assert signed == (y & live).bit_count() - 2 * (y & child).bit_count()
        digit = (signed + modulus // 2) % modulus - modulus // 2
        good &= digit == signed
        result += digit << i
        live = child
    result %= 1 << len(chain)
    if good:
        assert result == y.bit_count()
    return result, good


def check():
    total, counts = 0, Counter()
    for n, levels, branch in product((2, 4, 8), (1, 2, 3), (2, 3)):
        for d in range(1, n + 1):
            size, c = forest(n, d, levels, branch)
            total += size
            counts.update(c)
    assert min(counts.values()) > 0
    print("coefficient count", total, sorted(counts.items()), flush=True)
    errors = Counter()
    for y, u, v, mod in product(OLD, OLD, OLD, (2, 4, 8)):
        value, good = recover(y, 3, (u, v), mod)
        errors[mod, good, value == y.bit_count()] += 1
    assert errors[8, True, True] == 512
    assert errors[2, False, False]
    print("thinning", sorted(errors.items()), flush=True)


def signed():
    f, _ = circuit(400, source=lambda: instance(0, 0))
    n, raw = f.full()
    perm, clauses = rename(n, raw, Random(847))
    del raw
    print("signed", n, len(clauses), flush=True)
    assert n == 1110940 and len(clauses) == 4614869
    variants = {
        (y, p): instance(y, p) for y, p in product(OLD, range(2))
    }
    base = variants[0, 0][0]
    edits = {
        j for rows, *_ in variants.values()
        for j, row in enumerate(rows) if row != base[j]
    }
    assert len(edits) == 16

    def pattern(row):
        return tuple(perm[t] if t > 0 else -perm[-t] for t in row)

    keys = {frozenset(pattern(base[j])): j for j in edits}
    slots = {}
    sites = {abs(t) for v in keys for t in v}
    for i, c in enumerate(clauses):
        if abs(c[0]) in sites:
            j = keys.get(frozenset(c))
            if j is not None:
                assert j not in slots
                slots[j] = i, tuple(pattern(base[j]).index(t) for t in c)
    assert set(slots) == edits
    loops = [abs(perm[f.tags[i, i]]) for i in range(8)]
    change = [change_bits(f, z) for z in range(32)]
    assert all(a.bit_count() == 4 for a in change)
    assert change[8:] == change[:8] * 3
    assert len(set(change)) == 8
    # Fixed pin and coefficient slot locations. The reader sees signs
    # of pins and the choice of copy versus XOR at the public gate.
    pin = [next(j for j in edits if A + i in map(abs, base[j])
                and base[j] == variants[0, 1][0][j]) for i in range(3)]
    gate = next(j for j in edits if variants[0, 1][0][j] != base[j])

    def read(rows, tape):
        def changed(j):
            return frozenset(rows[slots[j][0]]) != frozenset(pattern(base[j]))

        payload = sum(int(changed(j)) << i for i, j in enumerate(pin))
        p = int(changed(gate))
        count, _ = recover(payload, 3, tape, 8)
        old = 1 | (payload << 1) | (int(count >= 2) << 4)
        root = sum(((old & r).bit_count() % 2) << i
                   for i, r in enumerate((5 ^ (p << 4), 0, 17)))
        j = (change[root] & -change[root]).bit_length() - 1
        return loops[j]

    score = Counter()
    for (y, p), (rows, w, z, _) in variants.items():
        for j, (i, order) in slots.items():
            c = pattern(rows[j])
            clauses[i] = tuple(c[u] for u in order)
        x0, x1 = (relabel(word, perm) for word in f.pair(w))
        assert satisfied(clauses, x0, x1)
        assert change[z] == sum(bit(x0 ^ x1, t) << j for j, t in enumerate(loops))
        for tape in product(OLD, repeat=2):
            index = read(clauses, tape)
            assert bit(x0 ^ x1, index)
            j = loops.index(index)
            score[j] += 1
    den = 32 * sum(score.values())
    hits = sum(a * sum((c >> j) & 1 for c in change) for j, a in score.items())
    print("hits", sum(score.values()), sorted(score.items()),
          "synthetic", Fraction(hits, den), "sign gap", Fraction(2 * hits, den) - 2)
    assert hits < den


if __name__ == "__main__":
    check()
    signed()
