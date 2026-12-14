"""Raw physical controls for recognition versus finding one public zero."""
from itertools import combinations, product
from math import comb
from random import Random

from check_mixing_the_affine_information_in_a_fixed_polar_map import hidden, scramble, truth
from check_hidden_interval_activations_without_linear_pruning import growth
from origins_of_a_mixed_activation_map import certifies, origin_test, shift, synthesize
from recovering_the_activated_cubic_system_from_one_hidden_map import (
    Span, bits, solver, values,
)


def physical(names, desired):
    return solver(len(names), [f >> 1 for f in names]).solve(values(names, 1) ^ desired)


def writer(n, active, correction, seed):
    N, _, names = hidden(n, set(), seed)
    rows = scramble(synthesize(names, active, correction), Random(seed+101))
    return N, names, rows + [rows[0] ^ rows[-1], rows[1], 0]


def certify_origin(R, names, active, z):
    """Use the fixture only for checking the public reader's return."""
    n, N = R.chart.n, R.chart.N
    origin = R.full_origin(z)
    old = values(names[3:3+n], (origin << 1) | 1)
    moved, signs = shift(names, active, old)
    # A full physical origin leaves b and all slack arbitrary. Normalize
    # this particular reading in a genuine chart with the same equations.
    slack = 8*comb(n, 3)
    for j in bits(values(moved, (origin << 1) | 1)):
        assert j == 1 or j >= N-slack
        moved[j] ^= 1 ^ moved[0 if j == 1 else 2]
    assert not values(moved, (origin << 1) | 1)
    assert certifies(N, R.chart.rows, moved, signs)
    return old, sum(not k % 8 for k in signs)


def audit(n, active, goal, seed, small=False):
    # goal is the set of activated indicators required to be ONE for
    # legal-origin recovery. The witness problem always asks for zero.
    correction = {i for i in active if not i % 8} ^ set(goal)
    N, names, rows = writer(n, active, correction, seed)
    R = origin_test(N, rows)
    c = R.chart
    assert R.a == names[0] >> 1
    assert c.center == names[2] >> 1 and c.offset == names[2] & 1
    assert len(R.minus_anchor)+1 == len(c.rows)
    target = sum(1 << i for i in goal)
    enabled = sum(1 << i for i in active)
    literal = [i for i in range(1 << n) if truth(n, i) & enabled == target]
    assert bool(R.syndrome) == bool(target)
    result = [certify_origin(R, names, active, z) for z in R.readings(1 << n)]
    assert sorted(result) == [(i, len(goal)) for i in literal]
    if small:
        # Try every possible translation, including all incorrect ones.
        checks = []
        for i in range(1 << n):
            f, signs = shift(names, active, i)
            if certifies(N, rows, f, signs):
                checks.append(i)
        assert checks == literal
    return R, names, literal


def guard(n, active):
    """One fresh helper per signed first literal, two private marker pins."""
    old = list(combinations(range(n), 3))
    used = sorted({(old[k//8][0], k & 1) for k in active})
    umap = {m: n+i for i, m in enumerate(used)}
    g = n + len(used)
    count = g+3
    new = list(combinations(range(count), 3))

    def slot(pattern):
        order = tuple(sorted(pattern))
        return 8*new.index(order)+sum(pattern[j] << h for h, j in enumerate(order))

    marker = slot({g: 1, g+1: 0, g+2: 0})
    out = {marker}
    for k in active:
        i, j, l = old[k//8]
        first = k & 1
        u = umap[i, first]
        out.add(slot({g: 1, i: first, u: 0}))
        out.add(slot({u: 1, j: k >> 1 & 1, l: k >> 2 & 1}))
    assert all(k % 8 for k in out)
    return count, out, marker


def unchanged(active, seed):
    n, new, marker = guard(3, active)
    # Both uncorrected and corrected files share all literal clauses.
    base, names, old = audit(n, new, set(), seed)
    altered, same, ids = audit(n, new, {marker}, seed)
    assert names == same and len(names) == 543
    assert {i & 7 for i in ids} == set(range(8))-active
    lhs, rhs = base.chart, altered.chart
    assert lhs.variables == rhs.variables
    assert lhs.center == rhs.center and lhs.offset == rhs.offset
    assert lhs.stats == rhs.stats
    assert all((a ^ b) >> (lhs.N+1) == 0 for a, b in zip(lhs.rows, rhs.rows, strict=True))
    # The order of the two computed bases can differ. Their anchored
    # cubic spans agree, though the unanchored affine spans differ.
    lm, L = lhs.cubics()
    rm, H = rhs.cubics()
    assert lm == rm and len(L) == len(H) == len(Span(L+H).basis)
    assert len(Span(lhs.affine+rhs.affine).basis) == len(L)+1
    print("anchored ranks", len(L), len(H), len(Span(L+H).basis),
          "affine joint", len(L)+1, "offsets", base.syndrome, altered.syndrome)
    assert base.toggle == altered.toggle
    assert not base.syndrome and altered.syndrome
    witness = physical(names, 3)
    assert lhs.verify(witness) and rhs.verify(witness)
    assert certifies(lhs.N, lhs.rows, names, new)
    assert not certifies(lhs.N, rhs.rows, names, new)
    for z in range(1 << n):
        x = lhs.complete(z)
        assert x == rhs.complete(z) and lhs.verify(x) == rhs.verify(x)
    print("guard", sorted(active), "N", lhs.N, "rows", len(lhs.rows),
          "before", len(old), "after", ids, "given same witness", witness)


def small():
    # Each of the eight slots absent, active with wanted zero, or active
    # with wanted one. Exactly one of the eight indicators holds at a point.
    legal = proposals = 0
    for seed, values_ in enumerate(product(range(3), repeat=8)):
        active = {i for i, a in enumerate(values_) if a}
        goal = {i for i, a in enumerate(values_) if a == 2}
        _, _, result = audit(3, active, goal, seed, True)
        legal += bool(result)
        proposals += len(result)
    assert legal == 255+8*128 and proposals == 8*256
    print("all ternary files", 3**8, "translations", 8*3**8,
          "legal", legal, "full certifications", proposals)


if __name__ == "__main__":
    for yes in (False, True):
        active, goal = growth(4, yes)
        R, names, answers = audit(4, active, set(), 473, True)
        assert answers == ([goal] if yes else [])
        assert R.readings(16) == [k for k in range(16) if R.chart.verify(R.chart.complete(k))]
        print("ordinary", yes, "origins", answers, "public readings", R.readings(16))
    small()
    for stop in (7, 8):
        unchanged(set(range(stop)), 1947)
