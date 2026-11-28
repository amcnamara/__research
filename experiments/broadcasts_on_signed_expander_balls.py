"""Fractional coverage certificates, overlapping weighted reads and local gauge recovery."""

from collections import defaultdict, deque
from fractions import Fraction as F
from math import ceil
from random import Random

from local_sign_flip_masks import local_rules, masks, paired_word
from sampler_local_views import bit, clause_fails, signed_clauses
from signed_expander_passive_escape import regular_double


def neighbors(side):
    n, edges = regular_double(side)
    adj = [{i} for i in range(n)]
    for i, j in edges:
        adj[i].add(j)
        adj[j].add(i)
    return adj, edges


def grow(word, adj):
    result = word
    while word:
        low = word & -word
        for v in adj[low.bit_length()-1]:
            result |= 1 << v
        word ^= low
    return result


def next_balls(balls, adj):
    result = []
    for row in adj:
        ball = 0
        for v in row:
            ball |= balls[v]
        result.append(ball)
    return result


def certificates(balls):
    n = len(balls)
    by_size = defaultdict(list)
    for i, b in enumerate(balls):
        by_size[b.bit_count()].append(i)
    maximum = max(by_size)
    # Uniform dual weight and ceiling 1/maximum at every site.
    lower = F(n, 4*maximum)
    candidates = total_degree = 0
    for volume in sorted(by_size, reverse=True):
        group = by_size[volume]
        candidates |= sum(1 << i for i in group)
        total_degree += len(group)*volume
        weight = F(n, 4*total_degree)
        counts = [(ball & candidates).bit_count() for ball in balls]
        if max(counts)*weight <= 1:
            # Primal x=weight on these centers. y_v=1-weight*counts[v].
            assert sum(counts) == total_degree
            assert n-weight*sum(counts) == F(3*n, 4)
            upper = candidates.bit_count()*weight
            assert upper >= lower
            return lower, upper
    raise AssertionError("a fractional coverage certificate was expected")


def greedy(balls, target):
    uncovered = (1 << len(balls))-1
    chosen = 0
    while len(balls)-uncovered.bit_count() < target:
        site = max(range(len(balls)), key=lambda i: (balls[i] & uncovered).bit_count())
        chosen |= 1 << site
        uncovered &= ~balls[site]
    return chosen, ((1 << len(balls))-1) ^ uncovered


def ball_union(balls, centers):
    covered = 0
    while centers:
        low = centers & -centers
        covered |= balls[low.bit_length()-1]
        centers ^= low
    return covered


def decode(adj, h, centers, radius):
    # Each selected path is computed on the unsigned graph. Its signed
    # parity can be read at its destination with access to radius radius-1.
    roots = [i for i in range(len(adj)) if bit(centers, i)]
    parent = {i: i for i in roots}
    level = {i: 0 for i in roots}
    queue = deque(roots)
    while queue:
        u = queue.popleft()
        if level[u] == radius:
            continue
        for v in sorted(adj[u]):
            if v not in parent:
                parent[v], level[v] = u, level[u]+1
                queue.append(v)
    anchor_bits = {v: bit(h, v)^bit(h, roots[0]) for v in roots}
    assert not anchor_bits[roots[0]]
    word = 0
    for v in parent:
        u, value = v, 0
        while parent[u] != u:
            value ^= bit(h, u)^bit(h, parent[u])
            u = parent[u]
        word |= (value ^ anchor_bits[u]) << v
    return word, len(parent)


def test_covers():
    rng = Random(914447)
    exact = fixtures = decodes = 0
    for side in (8, 16, 32, 64):
        adj, edges = neighbors(side)
        n = len(adj)
        balls = [1 << i for i in range(n)]
        for radius in range(1, 5):
            balls = next_balls(balls, adj)
            lower, upper = certificates(balls)
            assert upper/lower < F(1015, 1000)
            core, covered = greedy(balls, ceil(F(n, 7)))
            assert core.bit_count() <= ceil(upper)
            expanded, expanded_cover = core, covered
            while 32*expanded_cover.bit_count() < 31*n:
                expanded = grow(expanded, adj)
                expanded_cover = grow(expanded_cover, adj)
            assert ball_union(balls, expanded) == expanded_cover
            if side in (8, 16):
                all_centers, _ = greedy(balls, n)
                for _ in range(3):
                    h = sum(1 << i for i in rng.sample(range(n), n//2))
                    clauses = tuple(signed_clauses(edges, h))
                    for centers in (expanded, all_centers):
                        y, seen = decode(adj, h, centers, radius)
                        d = min((y^h).bit_count(), n-(y^h).bit_count())
                        bad = sum(clause_fails(y, c) for c in clauses)
                        assert d <= n-seen and bad <= 9*d
                        if centers == all_centers:
                            assert d == bad == 0
                        decodes += 1
            print(f"n={n:4} reach={radius}  fractional cost [{lower}, {upper}], "
                  f"{core.bit_count()} greedy anchor(s) cover at least n/7 sites.")
            exact += int(lower == upper)
            fixtures += 1
    return exact, fixtures, decodes


def weighted_reads():
    count = 0
    for side, reach in ((2, 1), (3, 1), (3, 2)):
        adj, _ = neighbors(side)
        n = len(adj)
        half = n//2
        balls = [1 << i for i in range(n)]
        for _ in range(reach):
            balls = next_balls(balls, adj)
        edges, rules = local_rules(side, reach-1)
        raw = [1+(v % 3) for v in range(n)]
        den = max(sum(raw[v] for v in range(n) if bit(b, v)) for b in balls)
        for i in range(half):
            readers = balls[i] | balls[i+half]
            assert sum(raw[v] for v in range(n) if bit(readers, v)) <= 2*den
        atoms = []
        for z in range(1 << half):
            h = paired_word(z, half)
            atoms.append(tuple(h^m for m in masks(h, edges, rules)))
        for j in range(3):
            for flip in (0, (1 << n)-1):
                errors = [a[j]^flip for a in atoms]
                mgf = sum(F(1, 3**sum(raw[v] for v in range(n) if bit(w, v))) for w in errors)/len(errors)
                assert mgf**(2*den) <= ((1+F(1, 3**(2*den)))/2)**sum(raw)
                rare = F(sum(4*w.bit_count() <= n for w in errors), len(errors))
                assert rare**(8*den) <= 3**(n*max(raw))*F(2, 3)**(4*sum(raw))
                count += 2
    return count


if __name__ == "__main__":
    exact, fixtures, decodes = test_covers()
    assert F(9, 10)*F(11, 48)*F(37, 48) > F(5, 32)
    assert F(95*5, 32)-1-11-F(11, 16) == F(69, 32)
    print(f"Exact fractional optima on {exact} of {fixtures} fixtures, {decodes} literal local decodes.")
    print(f"Verified {weighted_reads()} weighted sign-read moment and tail inequalities.")
