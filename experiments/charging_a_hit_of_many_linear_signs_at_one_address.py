"""Adaptive affine membership on literal polarities of a proper two-word print.

Each branch can use a different affine mask, even though a query gets
only the truth value of a whole conjunction. The optimization is for a
fixed reduced exterior. Use --full to check the signed physical words.
"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations
from sys import argv

import numpy as np

import the_cost_of_joint_xor_outputs_on_the_switched_count as base

P = base.P
N = 1 << P
U = tuple(range(N))


def system(basis, word, x):
    return all(base.parity(x & m) == word >> i & 1 for i, m in enumerate(basis))


def row_spaces(d):
    # Reduced echelon bases. Pivot columns are in increasing order
    # with column zero at the least significant bit.
    for pivots in combinations(range(P), d):
        terms = [(i, j) for i, a in enumerate(pivots)
                 for j in range(a+1, P) if j not in pivots]
        for param in range(1 << len(terms)):
            rows = [1 << j for j in pivots]
            for t, (i, j) in enumerate(terms):
                rows[i] |= (param >> t & 1) << j
            yield tuple(rows)


def all_tests(d):
    for basis in row_spaces(d):
        assert base.rank(basis) == d
        classes = [[] for _ in range(1 << d)]
        for x in U:
            word = sum(base.parity(x & v) << j for j, v in enumerate(basis))
            classes[word].append(x)
        for j, xs in enumerate(classes):
            assert len(xs) == 1 << (P-d)
            yield basis, j, tuple(xs)


def gains(hist):
    # Values at each of the eight changed diagonals for each affine bit.
    # Missing child coefficients come from subtraction on the same word.
    a = np.arange(2*N)
    xor = a[:, None] ^ a[None, :]
    free = hist[:, base.FREE, :].max(axis=2).sum(axis=1)
    prev = hist[:, base.TIED[0], :]
    for i in base.TIED[1:]:
        prev = (prev[:, xor] + hist[:, i, None, :]).max(axis=2)
    return free + prev[:, 0]


def optimum(labels):
    # Every nonempty flat is represented once. Also price a single
    # constant output per branch, where enumerating all masks suffices.
    characters = base.forms(())
    cells = np.array([[8 * int(labels[x] & 7 == i) - 1
                       for i in range(8)] for x in U], dtype=np.int16)
    scores = (cells[:, :, None] * characters.T[:, None, :]).reshape(N, -1)
    constant = cells @ np.array([[base.parity(m & a) for m in range(128)]
                                 for a in base.CHANGES], dtype=np.int16)
    total = scores.sum(axis=0).astype(np.int16)
    winners = []
    seen = set()
    for d in range(P+1):
        tests = list(all_tests(d))
        count = 1 << (P-d)
        points = np.array([xs for _, _, xs in tests], dtype=np.int16)
        for _, _, xs in tests:
            signature = sum(1 << x for x in xs)
            assert signature not in seen
            seen.add(signature)
        constant_hit = constant[points].sum(axis=1)
        constant_miss = constant.sum(axis=0) - constant_hit
        scalar = int((constant_hit.max(axis=1)+constant_miss.max(axis=1)).max())
        blocks = []
        for start in range(0, len(tests), 128):
            hit = scores[points[start:start+128]].sum(axis=1).astype(np.int16)
            blocks.append(gains(hit.reshape(-1, 8, 2*N)) +
                          gains((total-hit).reshape(-1, 8, 2*N)))
        opt = np.concatenate(blocks)
        m = int(np.argmax(opt))
        basis, word, xs = tests[m]
        missed = tuple(x for x in U if not system(basis, word, x))
        assert len(missed) + count == N
        policies = [base.optimum(labels, subset) for subset in (missed, xs)]
        masks = [p.masks() for p in policies]
        pick = [masks[int(system(basis, word, x))][x] for x in U]
        value = base.score(labels, pick, U)
        assert value[2] == opt[m] == sum(p.value for p in policies)
        print("rank, tests, fixed, affine (win, fresh, gain), basis and rhs",
              d, len(tests), scalar, value, basis, word)
        winners.append((value[2], pick, (basis, word)))
    assert len(seen) == 26387
    return winners


def dimension(xs):
    assert xs
    d = base.rank([x ^ xs[0] for x in xs])
    assert len(xs) == 1 << d
    return d


def answers(xs, query):
    """Return exact mass, answer and uniform input set for each child."""
    yes = tuple(x for x in xs if system(*query, x))
    if not yes or len(yes) == len(xs):
        return [(F(1), int(bool(yes)), xs)]
    r = dimension(xs) - dimension(yes)
    halves = set()
    # A uniform point of a hyperplane disjoint from the target,
    # with that hyperplane chosen uniformly, samples its complement.
    for m in range(1, N):
        tag = base.parity(m & yes[0])
        if all(base.parity(m & x) == tag for x in yes):
            cut = tuple(x for x in xs if base.parity(m & x) != tag)
            if cut:
                assert dimension(cut)+1 == dimension(xs)
                halves.add(cut)
    assert len(halves) == (1 << r)-1
    inc = Counter(x for a in halves for x in a)
    assert all(inc[x] == ((x not in yes) << (r-1)) for x in xs)
    scale = F(1, 1 << r)
    branches = [(scale, 1, yes)] + [(scale, 0, a) for a in sorted(halves)]
    avg = sum(w * (dimension(xs) - dimension(a)) for w, _, a in branches)
    assert avg == 1 + (r-1)*scale <= F(5, 4)
    return branches


def check_policy(label, rule):
    out = defaultdict(F)
    losses = defaultdict(F)
    leaves = 0

    def visit(xs, history, prob):
        nonlocal leaves
        query = rule(history)
        if query is None:
            losses[P-dimension(xs)] += prob
            for x in xs:
                out[(x, history)] += prob/len(xs)
            leaves += 1
            return
        for w, b, ys in answers(xs, query):
            visit(ys, history+(b,), prob*w)

    visit(U, (), F(1))
    for x in U:
        h = ()
        while (query := rule(h)) is not None:
            h += (int(system(*query, x)),)
        assert out[(x, h)] == F(1, N)
    assert sum(out.values()) == sum(losses.values()) == 1
    print(label, "leaves, loss law", leaves, {i: str(losses[i]) for i in sorted(losses)})
    return losses


def controls():
    independent = [((1 << i, 2 << i), 3) for i in (0, 2, 4)]
    common = [((1, 1 << i), 3) for i in range(1, 5)]
    dist = check_policy("disjoint", lambda h: independent[len(h)] if len(h) < 3 else None)
    assert dist == {3: F(27, 64), 4: F(27, 64), 5: F(9, 64), 6: F(1, 64)}
    check_policy("skew", lambda h: common[len(h)] if len(h) < 4 else None)

    def adaptive(h):
        return {
            (): ((9, 22, 42), 6),
            (0,): ((3, 10), 3), (1,): ((1, 2, 4, 8, 16, 32), 55),
            (0, 0): ((8, 16), 0), (1, 0): ((17, 22, 36), 1),
            (0, 1): ((9, 22, 42), 6)
        }.get(h)

    check_policy("adaptive", adaptive)
    check_policy("singleton", lambda h: None if h else ((1, 2, 4, 8, 16, 32), 18))


if __name__ == "__main__":
    controls()
    raw, labels = base.setup(1928)
    choices = optimum(labels)
    assert [v for v, _, _ in choices] == [192, 256, 264, 248, 232, 216, 205]
    best = max(choices, key=lambda a: a[0])
    assert best[2] == ((21, 34), 0)
    assert [system(*best[2], x) for x in (24, 25)] == [False, True]
    # Use the same comparison to choose the two adjacent settings as in
    # the earlier replay. Check the new unrestricted AND-of-parities
    # optimum there, including every named clause on both branches.
    if "--full" in argv:
        one = base.optimum(labels, U, (4, 59)).masks()
        base.physical_pair(raw, labels, [choices[0][1], one, best[1]])
