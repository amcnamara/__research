"""Finite controls for adaptive reveal floors and Gaussian sign rounding."""

from fractions import Fraction as F
from itertools import combinations, product
from math import acos, pi, sqrt
from statistics import NormalDist

SCOPES = ((0, 1, 2), (0, 1, 3), (2, 3, 4), (1, 4, 5), (2, 4, 5))
SIGNS = ((0, 0, 0), (1, 0, 1), (1, 1, 0), (0, 0, 1), (1, 0, 1))
FLOORS = (F(1, 3), F(1, 4), F(2, 5), F(1, 2), F(1, 5), F(1, 3))


def potential(word):
    total = 0
    for sites, signs in zip(SCOPES, SIGNS):
        observed = [word[i] ^ s for i, s in zip(sites, signs) if word[i] != -1]
        missing = [FLOORS[i] for i in sites if word[i] == -1]
        if len(set(observed)) > 1:
            continue
        if len(missing) == 3:
            total += min(a*b for a, b in combinations(missing, 2))
        elif len(missing) == 2:
            total += missing[0]*missing[1]
        elif len(missing) == 1:
            total += missing[0]
        else:
            total += 1
    return total


def check_reveals():
    potentials = {word: potential(word) for word in product((-1, 0, 1), repeat=6)}
    count = 0
    for word, before in potentials.items():
        for i in range(len(word)):
            if word[i] != -1:
                continue
            branches = [potentials[word[:i] + (bit,) + word[i+1:]] for bit in (0, 1)]
            for prob in (FLOORS[i], 1-FLOORS[i]):
                assert (1-prob)*branches[0] + prob*branches[1] >= before
                count += 1
            assert abs(branches[1]-branches[0]) <= sum(i in row for row in SCOPES)
    for p in (F(1, 5), F(1, 3), F(1, 2)):
        # A signed star tree on a triple, both child literal transitions anticorrelated.
        fail = sum(F(1, 2)*(p if a == b else 1-p)*(p if a == c else 1-p)
                   for a, b, c in product((0, 1), repeat=3) if a == b == c)
        assert fail == p*p
    return count


def dot(u, v):
    return sum(a*b for a, b in zip(u, v))


def quantiles(variance, size):
    if not variance:
        return [F(0)]
    return [F(round(sqrt(float(variance))*NormalDist().inv_cdf((i+0.5)/size)*10**8), 10**8)
            for i in range(size)]


def projected_pair_grid(row, other, size):
    # Rational LDL of their 2-by-2 Gram, including zero pivots and negative correlation.
    a, b, d = dot(row, row), dot(row, other), dot(other, other)
    slope = F(b, a) if a else F(0)
    return [(u, slope*u+v) for u in quantiles(a, size) for v in quantiles(d-b*slope, size)]


def check_gaussian():
    rows = ((1, 0, 0, 0), (1, 1, 0, 0), (0, 1, 1, 0),
            (0, 1, -1, 0), (1, 0, 0, 1), (-1, 0, 0, 0))
    pairs = [(i, j, si ^ sj) for sites, signs in zip(SCOPES, SIGNS)
             for (i, si), (j, sj) in combinations(zip(sites, signs), 2)]
    size = 11
    offsets = [F(0)]*len(rows)

    def expected_loss(prefix, grids):
        costs = F(0)
        for (i, j, sign), grid in zip(pairs, grids):
            equal = sum(((prefix[i]+u >= 0) == (prefix[j]+v >= 0)) ^ sign for u, v in grid)
            costs += F(equal, len(grid))
        return (costs-len(SCOPES))/2

    def grids_after(cut):
        return [projected_pair_grid(rows[i][cut:], rows[j][cut:], size) for i, j, _ in pairs]

    approx_mean = expected_loss(offsets, grids_after(0))
    agreement_sum = 0
    for i, j, sign in pairs:
        corr = dot(rows[i], rows[j])/sqrt(dot(rows[i], rows[i])*dot(rows[j], rows[j]))
        p_equal = 1-acos(max(-1, min(1, corr)))/pi
        agreement_sum += 1-p_equal if sign else p_equal
    mean = (agreement_sum-len(SCOPES))/2
    assert abs(float(approx_mean)-mean) < 0.12
    for k in range(len(rows[0])):
        grids = grids_after(k+1)
        choices = [[s + row[k]*v for s, row in zip(offsets, rows)] for v in quantiles(1, size)]
        offsets = min(choices, key=lambda one: expected_loss(one, grids))
    bits = [int(v < 0) for v in offsets]
    loss = sum(len({bits[i] ^ s for i, s in zip(sites, signs)}) == 1
               for sites, signs in zip(SCOPES, SIGNS))
    assert loss == expected_loss(offsets, grids_after(len(rows[0])))
    assert loss <= mean
    return float(approx_mean), mean, loss


def check_whole_triples():
    triples = [t for t in combinations(range(1, 8), 3) if t[0] ^ t[1] == t[2]]
    signs = [tuple((i >> j) & 1 for j in range(3)) for i in range(7)]
    forests = records = 0
    for mask in range(128):
        selected = {i for i in range(7) if mask >> i & 1}
        seen, done, roots, steps = set(), set(), [], []
        cyclic = False
        for root in range(1, 8):
            if root in seen:
                continue
            roots.append(root)
            seen.add(root)
            queue = [root]
            while queue:
                parent = queue.pop(0)
                for e in sorted(selected - done):
                    scope = triples[e]
                    if parent not in scope:
                        continue
                    kids = tuple(site for site in scope if site != parent)
                    if any(child in seen for child in kids):
                        cyclic = True
                        break
                    done.add(e)
                    seen.update(kids)
                    queue.extend(kids)
                    steps.append((e, parent, kids))
                if cyclic:
                    break
            if cyclic:
                break
        if cyclic:
            continue
        assert done == selected
        forests += 1
        certified = count = 0
        support = set()
        for root_bits in product((0, 1), repeat=len(roots)):
            for seeds in product(range(3), repeat=len(steps)):
                word = dict(zip(roots, root_bits))
                independent = set(roots)
                for (e, parent, kids), seed in zip(steps, seeds):
                    polar = dict(zip(triples[e], signs[e]))
                    opposite = 1 ^ word[parent] ^ polar[parent]
                    children = ((0, 1), (1, 0), (opposite, opposite))[seed]
                    if seed < 2:
                        independent.update(kids)
                    for v, literal in zip(kids, children):
                        word[v] = literal ^ polar[v]
                atom = tuple(word[v] for v in range(1, 8))
                assert atom not in support
                support.add(atom)
                flags = [len({word[v] ^ s for v, s in zip(t, signs[e])}) == 1
                         for e, t in enumerate(triples)]
                assert not any(flags[e] for e in selected)
                certified += sum(bad and all(v in independent for v in t)
                                 for t, bad in zip(triples, flags))
                count += 1
        assert 27 * certified >= 2 * (7 - len(selected)) * count
        records += count
    return forests, records


if __name__ == '__main__':
    print('Exact adaptive conditional inequalities checked:', check_reveals())
    estimate, mean, loss = check_gaussian()
    print(f'Rank-four control, quantile mean {estimate:.6f}, Gaussian mean {mean:.6f}, final loss {loss}')
    print('Whole-triple forests and seed records:', *check_whole_triples())
