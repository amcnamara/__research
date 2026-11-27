"""Exact last-reset scoring against direct sampling of signed native forests."""

from collections import Counter
from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import product
from math import prod
from random import Random


@dataclass(frozen=True)
class Block:
    guard: int
    left_flip: int
    parent: int
    parent_flip: int
    child: int
    child_flip: int


def bit_form(index):
    return 1 << (index + 1)


def sign(value):
    return -1 if value & 1 else 1


WALSH = [Q(sum(sign((mask & word).bit_count()) for word in (3, 5, 6)), 8)
         for mask in range(8)]


def paths(roots, forest):
    rooted = {vertex: (index, ()) for index, vertex in enumerate(roots)}
    for k, edge in enumerate(forest):
        root, path = rooted[edge.parent]
        assert edge.child not in rooted
        rooted[edge.child] = root, (*path, k)
    return rooted


def last_cases(vertex, rooted, forest, guard_count):
    root, path = rooted[vertex]
    for last in range(-1, len(path)):
        required = {}
        if last == -1:
            form = bit_form(guard_count + root)
        else:
            required[path[last]] = 1
            form = forest[path[last]].child_flip
        for index in path[last + 1:]:
            required[index] = 0
            edge = forest[index]
            form ^= (bit_form(edge.guard) ^ edge.left_flip ^ 1 ^
                     edge.parent_flip ^ edge.child_flip)
        yield required, form


def weighted_character(required, form, forest, guard_probs, reset_probs, root_probs):
    weights = [[1 - p, p] for p in guard_probs + root_probs]
    for index, expected in required.items():
        edge = forest[index]
        for bit in (0, 1):
            reset = (1 - (bit ^ edge.left_flip)) * reset_probs[index]
            weights[edge.guard][bit] *= reset if expected else 1 - reset
    return sign(form) * prod(a + (sign(form >> (i + 1)) * b)
                             for i, (a, b) in enumerate(weights))


def joint_rejection(forest, checks, roots, gp, rp, hp):
    rooted = paths(roots, forest)
    vertices = sorted({v for edge in checks for v in (edge.parent, edge.child)})
    lists = [last_cases(v, rooted, forest, len(gp)) for v in vertices]
    total = Q(0)
    for options in product(*lists):
        req = {}
        forms_by_vertex = {}
        for v, (conditions, form) in zip(vertices, options):
            if any(req.get(i, b) != b for i, b in conditions.items()):
                break
            req.update(conditions)
            forms_by_vertex[v] = form
        else:
            terms = {0: Q(1)}
            for edge in checks:
                forms = (bit_form(edge.guard) ^ edge.left_flip,
                         forms_by_vertex[edge.parent] ^ edge.parent_flip,
                         forms_by_vertex[edge.child] ^ edge.child_flip)
                next_terms = Counter()
                for mask, coeff in enumerate(WALSH):
                    combined = 0
                    for k, form in enumerate(forms):
                        if mask & (1 << k):
                            combined ^= form
                    for old, weight in terms.items():
                        next_terms[old ^ combined] += weight * coeff
                terms = next_terms
            total += sum(c * weighted_character(req, f, forest, gp, rp, hp)
                         for f, c in terms.items() if c)
    return total


def raw_mean(forest, checks, roots, gp, rp, hp):
    # Forest blocks always pass. Score all other blocks, including their guard.
    return sum(joint_rejection(forest, [edge], roots, gp, rp, hp) for edge in checks)


def direct_cost(forest, checks, roots, guards, resets, heads):
    labels = dict(zip(roots, heads))
    for edge, coin in zip(forest, resets):
        active = guards[edge.guard] ^ edge.left_flip
        parent_lit = labels[edge.parent] ^ edge.parent_flip
        child_lit = 0 if coin and not active else parent_lit ^ (1 - active)
        labels[edge.child] = child_lit ^ edge.child_flip
    def rejected(edge):
        return ((guards[edge.guard] ^ edge.left_flip)
                + (labels[edge.parent] ^ edge.parent_flip)
                + (labels[edge.child] ^ edge.child_flip)) == 2
    assert not any(map(rejected, forest))
    return sum(map(rejected, checks))


def direct_mean(forest, checks, roots, gp, rp, hp, power=1):
    total = Q(0)
    for word in product((0, 1), repeat=len(gp + rp + hp)):
        mass = prod(p if b else 1 - p for b, p in zip(word, gp + rp + hp))
        if mass:
            cost = direct_cost(forest, checks, roots, word[:len(gp)],
                               word[len(gp):len(gp + rp)], word[len(gp + rp):])
            total += mass * cost**power
    return total


def check_case(rng):
    def edge(i, j):
        return Block(rng.randrange(3), rng.randrange(2), i, rng.randrange(2),
                     j, rng.randrange(2))
    roots = [0, 4]
    forest = [edge(0, 1), edge(1, 2), edge(1, 3), edge(4, 5)]
    checks = [edge(2, 3), edge(2, 5), edge(0, 3)]
    groups = [[Q(rng.randrange(1, 4), 4) for _ in range(n)] for n in (3, 4, 2)]
    initial = raw_mean(forest, checks, roots, *groups)
    assert initial == direct_mean(forest, checks, roots, *groups)
    second = sum(joint_rejection(forest, pair, roots, *groups)
                 for pair in product(checks, repeat=2))
    assert second == direct_mean(forest, checks, roots, *groups, power=2)
    best = initial
    for probs in groups:
        for i in range(len(probs)):
            estimates = []
            for bit in (0, 1):
                probs[i] = Q(bit)
                score = raw_mean(forest, checks, roots, *groups)
                assert score == direct_mean(forest, checks, roots, *groups)
                estimates.append(score)
            bit = int(estimates[1] < estimates[0])
            probs[i] = Q(bit)
            assert estimates[bit] <= best
            best = estimates[bit]
    return 1 + 2 * sum(map(len, groups))


def check_triangles():
    forest = [Block(0, 1, 0, 1, 1, 1), Block(1, 1, 1, 1, 2, 1)]
    chords = [Block(2, 1, 2, 1, 0, 0)]
    totals = Counter()
    for guards in product((0, 1), repeat=3):
        optimum = min(sum((guards[e.guard] ^ e.left_flip) + (x[e.parent] ^ e.parent_flip)
                          + (x[e.child] ^ e.child_flip) == 2 for e in forest + chords)
                      for x in product((0, 1), repeat=3))
        for policy in (0, 1):
            score = direct_cost(forest, chords, [0], guards, [policy] * 2, [0])
            totals[policy] += score
            if policy:
                assert score == optimum == int(not any(guards))
    assert totals == {0: 2, 1: 1}


def check_noisy_cuts():
    edges = [(0, 1), (1, 2), (2, 0), (2, 3)]
    noise = Q(1, 4)
    optimum = len(edges)
    for center in product((0, 1), repeat=4):
        uncut = sum(center[i] == center[j] for i, j in edges)
        actual = Q(0)
        for word in product((0, 1), repeat=4):
            p = prod(1 - noise if a == b else noise for a, b in zip(center, word))
            count = 0
            for i, j in edges:
                for pad in (0, 1):
                    clause_failures = sum(not (word[i] ^ flip or word[j] ^ flip or pad ^ z)
                                          for flip, z in product((0, 1), repeat=2))
                    assert clause_failures == (word[i] == word[j])
                count += clause_failures
            actual += p * count
        assert actual == 2 * noise * (1 - noise) * len(edges) + (1 - 2 * noise)**2 * uncut
        optimum = min(optimum, actual)
    assert optimum == Q(7, 4)


def check_connected_clauses():
    planted = (1, 0, 1, 0, 1, 1)
    clauses = [(group, forbidden) for group in (0, 3)
               for forbidden in product((0, 1), repeat=3)
               if forbidden != planted[group:group + 3]]
    forest = [Block(6 + i, 0, 3 * i, 0, 3 * i + 3, 0)
              for i in range(len(clauses) - 1)]
    checks = []
    for i, (group, forbidden) in enumerate(clauses):
        root = 3 * i
        forest.extend(Block(group + j, 1 ^ forbidden[j], root + j, 1, root + j + 1, 1)
                      for j in (0, 1))
        checks.append(Block(group + 2, 1 ^ forbidden[2], root + 2, 1, root, 0))
    costs = {}
    wires = tuple(i % 2 for i in range(len(clauses) - 1))
    for guards in product((0, 1), repeat=6):
        score = direct_cost(forest, checks, [0], guards + wires, [1] * len(forest), [0])
        assert score == sum(guards[g:g + 3] != planted[g:g + 3] for g in (0, 3))
        costs[guards] = score
    assert Counter(costs.values()) == {0: 1, 1: 14, 2: 49}
    for i in (2, 5, 0, 3, 1, 4):
        sums = [sum(v for guards, v in costs.items() if guards[i] == bit)
                for bit in (0, 1)]
        bit = int(sums[1] < sums[0])
        costs = {a: v for a, v in costs.items() if a[i] == bit}
    assert costs == {planted: 0}


def check_moment_gain():
    n = 13
    edges = [(i, (i + j) % n) for i in range(n) for j in range(1, 6)]
    tree = {(i, i + 1) for i in range(n - 1)}
    forest = [Block(0, 0, i, 0, i + 1, 0) for i in range(n - 1)]
    checks = [Block(0, 1, i, 0, j, 0) for i, j in edges if (i, j) not in tree]
    costs = [Q(direct_cost(forest, checks, [0], [1], [1] * len(forest), [head]),
               3 * len(edges)) for head in (0, 1)]
    bound = Q(len(checks), 3 * len(edges))
    assert costs == [0, bound]
    mean = sum(costs) / 2
    variance = sum((x - mean)**2 for x in costs) / 2
    assert mean > Q(1, 8) and mean - variance / (bound - mean) == 0
    # Make the zero-loss root exponentially rare. The degree-one polynomial
    # b-X still isolates it, and certifies a positive score at any target >0.
    rare = Q(1, 2**80)
    mu = (1 - rare) * bound
    second = (1 - rare) * bound**2
    third = (1 - rare) * bound**3
    threshold = Q(1, 8)
    signed_square = (threshold * (bound**2 - 2 * bound * mu + second)
                     - (bound**2 * mu - 2 * bound * second + third))
    assert signed_square == rare * threshold * bound**2 > 0


if __name__ == "__main__":
    random = Random(1974)
    means = sum(check_case(random) for _ in range(12))
    check_triangles()
    check_noisy_cuts()
    check_connected_clauses()
    check_moment_gain()
    print(f"{means} exact rational forest means checked against all seed words")
    print("12 second moments, all 8 clause fibers, 16 noisy cut centers and the variance gain passed")
