"""Priority among overlapping affine membership tests on signed old clauses.

Test a double accumulator at six variables. Recover one genuine address
bit from the number of hits modulo two, and optimize a priority rule on
that same list. --full replays the original printed words.
"""
from fractions import Fraction as Fr
from functools import cache
from itertools import combinations, permutations
from math import comb
from random import Random
from sys import argv
from unittest.mock import patch

import the_cost_of_joint_xor_outputs_on_the_switched_count as base
from measuring_the_first_projection_that_reads_a_switched_word import ternary

N = base.COUNT
P = base.P
ALL = (1 << N) - 1
X = range(N)
bit = base.bit
parity = base.parity


class Double(base.Old):
    def __init__(self, setting):
        super().__init__(2, 6, 1, setting)
        c = self.live[-1]
        self.signs = P
        for j in range(1, P):
            w = self.fresh()
            self.switched.append(w)
            self.rows.extend(ternary((c, -w), self.n))
            self.changed.append(len(self.rows))
            tag = setting >> j & 1
            self.rows.append((-c, w if tag else -w, 1))
            self.ops.append(("and", c, c if tag else 1, w))

        rng = Random(774)
        self.linear = {name: 1 << i for i, name in enumerate(self.switched)}
        names = self.switched*3
        for _ in range(2):
            rng.shuffle(names)
            current = [names[0]]
            for j in names[1:]:
                a = current[-1]
                assert a != j
                w = self.gate("xor", a, j)
                self.linear[w] = self.linear[a] ^ self.linear[j]
                current.append(w)
            names = current
        self.code = [self.linear[w] for w in names]
        # In this small example choose the first sampled set separating
        # all independent pairs. In the proof the samples precede Q.
        choices = list(combinations(names, 2))
        rng.shuffle(choices)
        waiting = {(x, y) for x, y in combinations(range(1, N), 2)}
        self.products = {}
        for a, b in choices:
            i, j = self.linear[a], self.linear[b]
            if not i or not j or i == j:
                continue
            residual = {(x, y) for x, y in waiting if
                        parity(i & x)*parity(j & y) == parity(i & y)*parity(j & x)}
            if residual == waiting:
                continue
            self.products[self.gate("and", a, b)] = i, j
            waiting = residual
            if not waiting:
                break
        assert not waiting
        assert all(len(set(map(abs, row))) == 3 for row in self.rows)


def encode():
    ref = Double(0)
    assert ref.n < 150
    words = []
    counts = []
    base_word = ref.inverse(0)
    for x in X:
        p = Double(x)
        w = p.inverse(0)
        change = 0
        for j, i in ref.linear.items():
            change |= parity(i & x) << (j-1)
        for j, (i, h) in ref.products.items():
            change |= (parity(i & x)*parity(h & x)) << (j-1)
        assert w == base_word ^ change
        words.append((w << 1)+1)
        counts.append(sum(parity(x & i) for i in ref.code))
    pairs = {a ^ b for a, b in combinations(words, 2)}
    assert len(pairs) == comb(N, 2) and 0 not in pairs
    print("old sites, clauses, minimum weight, products, distinct pair sums",
          ref.n, len(ref.rows), min(counts[1:]), len(ref.products), len(pairs))
    return ref, words


def events(ref, cols, v, constant):
    # Collapse all measured affine names to one affine parity. Its
    # constant is obtained on the reference setting, never on the target.
    linear = 0
    for j, m in ref.linear.items():
        if parity(cols[j] & v):
            linear ^= m
    rows = [(linear,)]
    rows.extend((i, j) for idx, (i, j) in ref.products.items() if parity(cols[idx] & v))
    masks = [sum(int(all(parity(x & m) for m in a)) << x for x in X) for a in rows]
    if parity(v & constant):
        masks[0] ^= ALL
    return masks


def best(labels, tests):
    regions = [sum(int((label & 7) == i) << x for x, label in enumerate(labels))
               for i in range(8)]
    cuts = list(base.DECODE.items())

    @cache
    def fixed(region):
        counts = [8*(region & r).bit_count()-region.bit_count() for r in regions]
        return max((sum(c for i, c in enumerate(counts) if b >> i & 1), -m)
                   for b, m in cuts)

    @cache
    def solve(region):
        # A test used earlier has no point left in region. A test
        # containing the whole region can be deferred to the end.
        best_gain = fixed(region)[0]
        best_path = ()
        for j, passing in enumerate(tests):
            a = region & passing
            if not a or a == region:
                continue
            remainder, path = solve(region ^ a)
            gain = fixed(a)[0] + remainder
            if gain > best_gain:
                best_gain = gain
                best_path = (j,) + path
        return best_gain, best_path

    value, path = solve(ALL)
    cells = [None]*N
    masks = [None]*N
    active = ALL
    for j in path+(-1,):
        part = active & (tests[j] if j >= 0 else ALL)
        chosen = -fixed(part)[1]
        for x in X:
            if part >> x & 1:
                cells[x] = j
                masks[x] = chosen
        active ^= part
    assert not active and base.score(labels, masks, X)[2] == value
    # Unused tests may be appended with the same default mask. All
    # entries can therefore be inspected for the comparison by parity.
    one = [0]*N
    for x, label in enumerate(labels):
        one[x] = -fixed(regions[label & 7])[1]
    return [-fixed(ALL)[1]]*N, masks, cells, path, one


def projector(n, d):
    # Squared discrete orthogonal polynomial kernel, checked entirely
    # with rational arithmetic on the integer nodes.
    weights = [Fr(0)]*(n+1)
    tail = Fr(1)
    for r in range(d+1):
        c = [Fr(sum((-1)**(r-i)*comb(r, i)*comb(j+i, r)*comb(n+r-j-i, r)
                    for i in range(r+1)), comb(n, r)) for j in range(n+1)]
        # c[0]=1 and lower-degree terms vanish by finite differences.
        assert c[0] == 1
        assert not any(sum(w*(i**t) for i, w in enumerate(c)) for t in range(r))
        term = tail * Fr(2*r+1, n+r+1)
        assert sum(w*w for w in c)*term == 1
        tail -= term
        weights = [a+term*b for a, b in zip(weights, c)]
    prob = [x*x/(1-tail) for x in weights]
    assert sum(prob) == 1 and prob[0] == 1-tail
    for _ in range(2*d+1):
        probdiff = [b-a for a, b in zip(prob, prob[1:])]
        prob = probdiff
    assert not any(prob)
    return tail


def priority(seed, full):
    ref, words = encode()
    rng = Random(seed)
    raw = [rng.getrandbits(25) for _ in range(ref.n+1)]
    cols = list(map(base.physical.fold, raw))
    labels = [base.dot(cols, w) for w in words]
    predictions = [0]*N
    lengths = []
    for i in range(5):
        tests = events(ref, cols, 1 << i, labels[0])
        lengths.append(len(tests))
        for x in X:
            predictions[x] |= (sum(t >> x & 1 for t in tests) & 1) << i
    assert predictions == labels
    tests = events(ref, cols, 1, labels[0])
    const, report, cells, path, allbits = best(labels, tests)
    print("lengths, first-bit order", lengths, path)
    # Use just that one list, changing the reported statistic. The
    # coefficient of the constant has already entered its first test.
    hits = [sum(t >> x & 1 for t in tests) for x in X]
    count_masks = [max(range(128),
                       key=lambda m: base.score(labels, [m]*N,
                           [x for x in X if hits[x] % 2 == j])[2])
                   for j in range(2)]
    by_count = [count_masks[y % 2] for y in hits]
    results = [base.score(labels, a, X) for a in (const, report, by_count, allbits)]
    print("win, fresh, gain units", results, "count masks", count_masks)
    assert [a[2] for a in results] == [96, 221, 256, 416]
    good = sum(abs(sum(1-2*(labels[x]&1) for x in X if cells[x] == j))
               for j in set(cells))

    # Check every ordering independently of the optimizer on diagonal
    # masks, allowing the best first-address-bit reply per outcome.
    ones = sum((z & 1) << x for x, z in enumerate(labels))

    def bias(region):
        return abs(region.bit_count() - 2*(region & ones).bit_count())

    def corr(order):
        current = ALL
        result = 0
        for j in order:
            result += bias(current & tests[j])
            current &= ~tests[j]
        return result+bias(current)

    assert len(tests) == 7
    top = max(corr(order) for order in permutations(range(7)))
    print("bit correlation numerators at chosen order, optimum, parity", good, top, N)
    assert (good, top) == (16, 30)
    pairs = [(x, x^(1<<i)) for x in X for i in range(P)
             if parity((const[x]^report[x])&base.CHANGES[labels[x]&7])
             and parity(report[x]&base.CHANGES[labels[x]&7])
             and not parity(report[x^(1<<i)]&base.CHANGES[labels[x^(1<<i)]&7])]
    assert pairs
    print("adjacent decisions", [(x, labels[x], cells[x], sum(t >> x & 1 for t in tests))
                                  for x in pairs[0]])
    if full:
        with patch.object(base, "Complete", Double):
            base.physical_pair(raw, labels, [const, report, by_count])


if __name__ == "__main__":
    for m in (2, 9, 32, 71):
        for d in (0, 1, m//2, min(m, 7)):
            projector(m, d)
    print("error with 512 positions and degree-48 endpoint kernel", float(projector(512, 48)))
    priority(1928, "--full" in argv)
