"""Finite controls for conditional raw 2-SAT and implicit Horn search."""

from collections import Counter, defaultdict, deque
from itertools import combinations, product
from random import Random

from three_hole_augmentations import two_sat


def bit(word, i):
    return (word >> (i - 1)) & 1


def truth(literal, word):
    return bit(word, abs(literal)) == (literal > 0)


def raw_loss(blocks, guards, rights):
    return sum((bit(guards, i) == target) + truth(u, rights) + truth(v, rights) == 2
               for i, target, u, v in blocks)


def binary(blocks, guards, selected):
    graph = defaultdict(list)
    clauses = []
    for label, (i, target, u, v) in enumerate(blocks):
        if i not in selected:
            continue
        pairs = [(-u, v), (u, -v)] if bit(guards, i) == target else [(-u, -v)]
        for a, b in pairs:
            clauses.append((a, b))
            graph[-a].append((b, label))
            graph[-b].append((a, label))
    return graph, clauses


def path(graph, start, limit):
    pred = {start: None}
    queue = deque([(start, 0)])
    while queue:
        u, level = queue.popleft()
        if level == limit:
            continue
        for v, label in graph[u]:
            if v in pred:
                continue
            pred[v] = u, label
            if v == -start:
                proof = []
                while v != start:
                    v, edge = pred[v]
                    proof.append(edge)
                return proof
            queue.append((v, level + 1))
    return None


def conflict(graph, sites, limit=None):
    for v in sorted(sites):
        one = path(graph, v, limit)
        if one is not None:
            two = path(graph, -v, limit)
            if two is not None:
                return set(one + two)
    return None


def separation(blocks, guards, limit=None):
    controls = {i for i, *_ in blocks}
    sites = {abs(v) for b in blocks for v in b[2:]}
    def test(selected):
        graph, clauses = binary(blocks, guards, selected)
        return conflict(graph, sites, limit), clauses

    proof, clauses = test(controls)
    if proof is None:
        return None, clauses
    controls = {blocks[e][0] for e in proof}
    for g in sorted(controls):
        if test(controls - {g})[0] is not None:
            controls.remove(g)
    return tuple(-g if bit(guards, g) else g for g in sorted(controls)), None


def horn_least(clauses, phase):
    renamed = [tuple(-u if bit(phase, abs(u)) else u for u in c) for c in clauses]
    word = 0
    while True:
        violated = next((c for c in renamed if not any(truth(u, word) for u in c)), None)
        if violated is None:
            return word ^ phase
        heads = [u for u in violated if u > 0]
        assert len(heads) <= 1
        if not heads:
            return None
        word |= 1 << (heads[0] - 1)


def solve(blocks, n_left):
    clauses = []
    pairs = set()
    phase = calls = resets = 0
    while True:
        guards = horn_least(clauses, phase)
        if guards is None:
            return 'refute', clauses, calls, resets
        calls += 1
        assert calls <= (4 * n_left * (n_left - 1) // 2 + 1) * (n_left + 1)
        c, binaries = separation(blocks, guards)
        if c is None:
            n_right = max(abs(u) for b in blocks for u in b[2:])
            true_sites = two_sat(n_right, binaries)
            assert true_sites is not None
            rights = sum(1 << (u - 1) for u in true_sites)
            assert raw_loss(blocks, guards, rights) == 0
            return 'word', guards, calls, resets
        assert not any(truth(u, guards) for u in c)
        clauses.append(c)
        restrictions = set(combinations(c, 2))
        if sum(not truth(u, phase) for u in c) > 1:
            assert any(not any(truth(u, phase) for u in p) for p in restrictions - pairs)
            pairs |= restrictions
            model = two_sat(n_left, pairs)
            if model is None:
                return 'orientation', clauses, calls, resets
            phase = sum(1 << (u - 1) for u in model)
            resets += 1
        else:
            pairs |= restrictions


def compile_paths(clauses):
    blocks, end, prior = [], 0, None
    for clause in clauses:
        r, rt, s, st = range(end + 1, end + 5)
        end += 4
        first = abs(clause[0])
        for t in (0, 1):
            blocks.extend([(first, t, r, rt), (first, t, -s, -st)])
        ports = [r] + list(range(end + 1, end + len(clause))) + [s]
        end += len(clause) - 1
        for lit, u, v in zip(clause, ports, ports[1:]):
            blocks.append((abs(lit), int(lit < 0), u, v))
        if prior is not None:
            blocks.append((first, 0, prior, r))
        prior = r
    return blocks


def masked(blocks, n_left, rng):
    n_right = max(abs(u) for b in blocks for u in b[2:])
    l, r = list(range(1, n_left + 1)), list(range(1, n_right + 1))
    rng.shuffle(l)
    rng.shuffle(r)
    left_flip, right_flip = rng.getrandbits(n_left), rng.getrandbits(n_right)
    def right(lit):
        i = abs(lit)
        return -r[i-1] if (lit < 0) ^ bit(right_flip, i) else r[i-1]
    result = [(l[i-1], p ^ bit(left_flip, i), right(u), right(v)) for i, p, u, v in blocks]
    rng.shuffle(result)
    return result


def carve(blocks, guards, radius, beta):
    remaining = list(blocks)
    d = Counter(abs(u) for b in blocks for u in b[2:])
    sites = set(d)
    assigned = {}
    charged = 0
    while sites:
        graph, _ = binary(remaining, guards, {b[0] for b in remaining})
        assert conflict(graph, sites, 2 * radius) is None
        u = min(sites)
        start = -u if path(graph, u, 2 * radius) is not None else u
        ball = {start}
        for _ in range(radius):
            boundary = [(v, e) for x in ball for v, e in graph[x] if v not in ball]
            if len(boundary) <= beta * sum(d[abs(x)] for x in ball):
                break
            ball.update(v for v, _ in boundary)
        else:
            raise AssertionError('No small outgoing boundary')
        assert all(-x not in ball for x in ball)
        labels = {e for _, e in boundary}
        charged += len(labels)
        for x in ball:
            assigned[abs(x)] = x > 0
        used = set(assigned)
        remaining = [b for e, b in enumerate(remaining)
                     if e not in labels and all(abs(w) not in used for w in b[2:])]
        sites -= used
    rights = sum(1 << (u - 1) for u in assigned if assigned[u])
    loss = raw_loss(blocks, guards, rights)
    assert loss <= charged <= 2 * beta * len(blocks)
    return loss, charged


def check_theta(k):
    blocks, next_site = [], 3
    for arm in range(3):
        route = [1] + list(range(next_site, next_site + k - 1)) + [2]
        next_site += k - 1
        for j, (u, v) in enumerate(zip(route, route[1:])):
            inactive = j == k // 2 and arm != 0
            sign = -1 if inactive and arm == 1 else 1
            blocks.append((len(blocks) + 1, int(inactive), sign * u, sign * v))
    controls = {b[0] for b in blocks}
    sites = set(range(1, next_site))
    for g in [None, *sorted(controls)]:
        graph, clauses = binary(blocks, 0, controls - {g})
        explicit = any(all(truth(a, y) or truth(b, y) for a, b in clauses)
                       for y in range(1 << len(sites)))
        assert explicit == (g is not None)
        cert = conflict(graph, sites)
        assert (cert is None) == explicit
        if not explicit:
            assert len(cert) == 3 * k
    return len(controls) + 1


def main():
    rng = Random(110503)
    small = compile_paths([(-1, 2, -3), (1, -2, 3)])
    partials = 0
    for state in product((-1, 0, 1), repeat=3):
        kept = {i + 1 for i, v in enumerate(state) if v >= 0}
        word = sum((v == 1) << i for i, v in enumerate(state))
        falsified = any(all(abs(l) in kept and not truth(l, word) for l in c)
                        for c in [(-1, 2, -3), (1, -2, 3)])
        graph, pairs = binary(small, word, kept)
        assert (two_sat(12, pairs) is None) == falsified == (conflict(graph, range(1, 13)) is not None)
        partials += 1
    local = compile_paths([(1, -2, 3)])
    for x in range(8):
        assert min(raw_loss(local, x, y) for y in range(64)) == int(x == 2)
    results, calls, resets = Counter(), 0, 0
    for trial in range(48):
        n = rng.randrange(3, 8)
        clauses = [(i,) for i in range(1, n + 1) if rng.randrange(4) == 0]
        for _ in range(2 * n):
            ids = rng.sample(range(1, n + 1), rng.randint(1, min(4, n)))
            c = [-i for i in ids]
            if rng.randrange(3):
                c[0] *= -1
            clauses.append(tuple(c))
        formula = masked(compile_paths(clauses), n, rng)
        yes = any(all(any(truth(l, x) for l in c) for c in clauses) for x in range(1 << n))
        outcome, _, q, h = solve(formula, n)
        assert outcome == ('word' if yes else 'refute')
        results[outcome] += 1
        calls += q
        resets += h
    # Seven complete-pattern exclusions give a unique semantic model, but
    # their actual minimal partial conflicts have no common Horn orientation.
    singleton = [tuple(-i if bit(w, i) else i for i in (1, 2, 3))
                 for w in range(8) if w != 1]
    outcome, learned, queries, _ = solve(compile_paths(singleton), 3)
    assert outcome == 'orientation'
    assert all(any(truth(lit, 1) for lit in c) for c in singleton)
    assert all(any(sum(not truth(lit, p) for lit in c) > 1 for c in learned) for p in range(8))
    theta = sum(check_theta(k) for k in range(2, 6))
    # One active negative 251-cycle. A contradiction needs 251 steps per
    # direction. The capped separator deliberately accepts a positive loss.
    n = 251
    ring = [(j, 0, j, j + 1 if j < n else -1) for j in range(1, n + 1)]
    loss, deleted = carve(ring, 0, 41, 0.2)
    assert 1 <= loss <= deleted
    print(f'{partials} partial assignments and all 8 clause optima; 48 masked connected '
          f'Horn instances: {dict(results)}, {calls} queries, {resets} phase changes.')
    print(f'Satisfiable singleton returned an orientation obstruction after {queries} queries.')
    print(f'{theta} full/edge-deleted theta checks at lengths 2 through 5; '
          f'251-cycle cap: actual loss {loss}, charged deletions {deleted}.')


if __name__ == '__main__':
    main()
