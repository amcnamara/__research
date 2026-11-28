"""Strict microscopic votes, generic shear neighborhoods and cold-pass budgets."""

from collections import defaultdict, deque
from fractions import Fraction as F
from itertools import product
from random import Random

from sampler_cut_mixtures import mgg_edges
from selector_votes_after_pin_reversal import mean, minimum_quadratic, offsets, work_false


def literal_votes():
    count = 0
    for degree in (2, 4, 6, 8):
        for neighbors in product(range(2), repeat=degree):
            if 2*sum(neighbors) == degree:
                continue
            target = int(2*sum(neighbors) > degree)
            for role, raw, gate, reward in product(("pin", "clause", "unused"), *([range(2)]*3)):
                old = work_false(1-target, role, raw, gate, reward)
                new = work_false(target, role, raw, gate, reward)
                work_gain = len(old) - len(new)
                changes = len(old ^ new)
                assert work_gain >= -2 and changes <= 3
                for copies in (3, 8, 23):
                    # Evaluate the two implication truth bits separately per edge.
                    before = [(not (1-target) or v, not v or (1-target)) for v in neighbors]
                    after = [(not target or v, not v or target) for v in neighbors]
                    gains = losses = 0
                    for old_bits, new_bits in zip(before, after):
                        gains += copies*sum(not a and b for a, b in zip(old_bits, new_bits))
                        losses += copies*sum(a and not b for a, b in zip(old_bits, new_bits))
                    assert gains-losses+work_gain >= 2*copies-2
                    assert gains+losses+changes <= 8*copies+3
                    count += 1
    return count


def budgets():
    window = (F(999, 1000), F(1))
    assert minimum_quadratic(lambda q: -mean(q), window) > F(33, 250)
    for sign in (0, 1):
        assert minimum_quadratic(lambda q: F(7, 500)-offsets(q)[sign], window) > 0
    # The slope of the signed mean in J is larger than 1/20.
    assert F(33, 250)*4 - F(7, 500)*27 == F(3, 20)
    assert 2*F(33, 250) - 8*F(7, 500) > F(1, 20)
    assert (F(1, 20)-F(1, 64))**2 * F(3, 18) > F(1, 5100)
    assert F(3, 64*342) == F(1, 7296)
    # ln 2 < 7/10 by four terms in the exponential series.
    z = F(7, 10)
    assert 1+z+z*z/2+z**3/6 > 2
    assert F(338000, 5100) > 94*z and F(338000, 7296) > 66*z
    assert 2**15 * F(1, 2**94) + 2*F(1, 2**66) < F(1, 10**19)
    eps, delta = F(1, 10**18), F(1, 10**5)
    for size in (1, 7, 1000, 10**7):
        w = 400000*size
        assert (w+13)*eps < delta and F(4*size, w) == delta
    assert 20 * (5*delta) < F(1, 512)
    assert 20 * (F(1, 20000)+2*delta) < F(1, 512)
    assert 2+5*delta < F(21, 10)
    assert (1-F(3, 8))*4 - F(21, 10) >= F(2, 5)
    assert (8-F(4, 5))**2 > 50  # (8 - 5 sqrt(2))/2 > 2/5.


IDENTITY = (1, 0, 0, 1, 0, 0)
# A map is written (a,b,c,d,x,y), acting as its linear matrix plus (x,y).
GENERATORS = (
    (1, 2, 0, 1, 0, 0), (1, 2, 0, 1, 1, 0),
    (1, -2, 0, 1, 0, 0), (1, -2, 0, 1, -1, 0),
    (1, 0, 2, 1, 0, 0), (1, 0, 2, 1, 0, 1),
    (1, 0, -2, 1, 0, 0), (1, 0, -2, 1, 0, -1),
)


def compose(g, h):
    a, b, c, d, x, y = g
    e, f, m, n, u, v = h
    return a*e+b*m, a*f+b*n, c*e+d*m, c*f+d*n, a*u+b*v+x, c*u+d*v+y


def ball(radius):
    vertices, level = {IDENTITY}, {IDENTITY}
    for _ in range(radius):
        level = {compose(g, h) for h in level for g in GENERATORS} - vertices
        vertices.update(level)
    return vertices


def apply(g, root, side):
    a, b, c, d, u, v = g
    x, y = root
    return (a*x+b*y+u) % side, (c*x+d*y+v) % side


def shear_checks():
    rng = Random(840130)
    lifted = ball(4)
    by_matrix = defaultdict(set)
    for h in lifted:
        by_matrix[h[:4]].add(h)
    quotient = {p: set() for p in by_matrix}
    for p in by_matrix:
        for g in GENERATORS:
            dest = compose(g, p+(0, 0))[:4]
            if dest in quotient:
                quotient[p].add(dest)
    assert sum(map(len, quotient.values())) == 2*(len(quotient)-1)
    queue = deque(p for p in quotient if len(quotient[p]) <= 1)
    remaining, peeled = set(lifted), 0
    while queue:
        p = queue.popleft()
        for h in by_matrix[p]:
            assert sum(compose(g, h) in remaining for g in GENERATORS) <= 2
            remaining.remove(h)
            peeled += 1
        for neighbor in quotient[p]:
            quotient[neighbor].remove(p)
            if len(quotient[neighbor]) == 1:
                queue.append(neighbor)
        quotient[p].clear()
    assert not remaining

    regular = irregular = 0
    small = ball(3)
    for side in (33, 65, 127, 256, 509, 1009, 4093):
        for root in [(0, 0), (1, 0)] + [(rng.randrange(side), rng.randrange(side)) for _ in range(50)]:
            labels, good = {}, True
            for h in sorted(small):
                v = apply(h, root, side)
                if v in labels and labels[v] != h[:4]:
                    good = False
                    break
                labels[v] = h[:4]
            if good:
                regular += 1
                for h in ball(2):
                    for g in GENERATORS:
                        z = apply(g, apply(h, root, side), side)
                        assert labels[z] == compose(g, h)[:4]
            else:
                irregular += 1
    assert regular and irregular
    return peeled, regular, irregular


def closure_and_energy():
    rng = Random(76014)
    counts = [0, 0]
    for side in (3, 4, 7, 10, 15):
        n = side*side
        edges = mgg_edges(side)
        adj = [[] for _ in range(n)]
        for u, v in edges:
            adj[u].append(v)
            adj[v].append(u)
        for _ in range(100):
            active = {v for v in range(n) if rng.random() < F(1, 5)}
            visited = set(active)
            seeds = {v for v in range(n) if len(adj[v]) != 8} | visited
            initial_cut = sum((u in active) != (v in active) for u, v in edges)
            strict = contrary = 0
            for _ in range(5*n):
                v = rng.randrange(n)
                ones = sum(u in active for u in adj[v])
                old = v in active
                if 2*ones == len(adj[v]):
                    on = bool(rng.randrange(2))
                else:
                    majority = 2*ones > len(adj[v])
                    on = majority if rng.randrange(40) else not majority
                    if on != majority:
                        contrary += 1
                        if on:
                            seeds.add(v)
                    elif on != old:
                        strict += 1
                if on:
                    active.add(v)
                    visited.add(v)
                else:
                    active.discard(v)
                counts[0] += 1
            cut = sum((u in active) != (v in active) for u, v in edges)
            assert 2*strict <= initial_cut-cut+8*contrary
            internal = sum(u in visited and v in visited for u, v in edges)
            assert 4*len(visited-seeds) <= internal
            if len(visited) <= n//2:
                boundary = sum((u in visited) != (v in visited) for u, v in edges)
                assert 2*internal+boundary <= 8*len(visited)
                assert boundary >= F(2, 5)*len(visited)
                assert len(visited) <= 20*len(visited & seeds)
            counts[1] += 1
    return counts


if __name__ == "__main__":
    budgets()
    print(f"{literal_votes()} microscopic role, neighbor and strength comparisons.")
    vertices, regular, exceptional = shear_checks()
    print(f"{vertices} lifted affine vertices peeled; {regular} generic and {exceptional} exceptional torus balls.")
    rings, traces = closure_and_energy()
    print(f"{rings} selector rings in {traces} literal disagreement and first-activation comparisons.")
