"""Literal cold-vote envelopes, active cores, precursor sets and quarter-row clock controls."""

from collections import Counter, deque
from fractions import Fraction as F
from itertools import combinations, product
from math import gcd, prod
from random import Random

from active_components_before_a_cold_pass import GENERATORS, ball, compose
from bounded_activity_chart_choice import rooted_sets
from sampler_cut_mixtures import mgg_edges
from selector_votes_after_pin_reversal import mean, offsets, work_false


def budgets():
    j = 40
    changes = 8+F(3, j)
    strict = F(33, 250)*(2-F(2, j))-F(7, 500)*changes-changes/(2*341)
    tie = F(4, 15*j)+F(7, 500)*changes
    assert strict > F(331, 2500)
    assert tie < F(13, 100) and (F(13, 100)-tie)**2/(2*changes) > F(1, 155000)
    a = 338000
    assert (F(331, 2500)-F(13, 100))*a*j/342 > 17*F(7, 10)+F(1, 341)+32*F(7, 3)
    assert F(a*j, 155000) > 16*F(7, 10)+32*F(7, 3)
    # ln 2 < .7 and ln 10 < 7/3 via positive Taylor terms.
    for z, value in ((F(7, 10), 2), (F(7, 3), 10)):
        total = term = F(1)
        for i in range(1, 12):
            term *= z/i
            total += term
        assert total > value
    assert 2**22*(F(2, 10**14)+F(2, 10**15)) < F(1, 10**7)
    assert F(15, 10**7)+F(12, 10**6) < F(1, 40000)
    assert 20*(F(1, 40000)+F(1, 10**5)+F(1, 10**14)) < F(1, 512)
    assert 64**8*F(2, 10**18) < F(2, 5)**8


def paired_field(q):
    theta = F(341, 342)**2
    def endpoint(weights):
        out = [(0, True, 1-q)]
        for i, w in enumerate(weights):
            out.extend(((i, True, q*theta*w), (i, False, q*(1-theta)*w)))
        return out
    joint = Counter()
    for (u, a, x), (v, b, y) in product(endpoint((F(1, 5), F(2, 5), F(2, 5))), endpoint([F(1, 3)]*3)):
        h = int(u == 0 and v != 0)-int(u == v != 0)
        joint[h if a and b else -1, h, h if a and b else 1] += x*y
    assert sum(joint.values()) == 1
    return joint


def votes():
    settings = 0
    degree = 8
    for nbr in product(range(2), repeat=degree):
        # Evaluate the literal directed implications, including multiplicity J in each direction.
        rows = [[(not value or x, not x or value) for x in nbr] for value in (0, 1)]
        eq = [sum(not a for row in table for a in row) for table in rows]
        assert sum(a != b for z, w in zip(*rows) for a, b in zip(z, w)) == degree
        for role, raw, gate, reward in product(("pin", "clause", "unused"), *([range(2)]*3)):
            before, after = [work_false(v, role, raw, gate, reward) for v in (0, 1)]
            gain = eq[0]-eq[1]
            total = 40*gain+len(before)-len(after)
            assert 40*degree+len(before ^ after) <= 40*8+3
            if gain:
                assert (total if gain > 0 else -total) >= 2*40-2
            else:
                assert abs(total) <= 2
            settings += 1
    computed = 0
    d = F(342, 341)
    for j in range(21):
        q = F(19980+j, 20000)
        law = paired_field(q)
        lo, mid, hi = [sum(values[k]*prob for values, prob in law.items()) for k in (0, 1, 2)]
        assert mid == mean(q) and (hi-mid, mid-lo) == offsets(q)
        assert -F(2, 15) <= mid <= -F(33, 250)
        assert max(hi-mid, mid-lo) < F(7, 500)
        improved = sum(d**upper*prob for (_, _, upper), prob in law.items())
        worsened = sum(d**(-lower)*prob for (lower, _, _), prob in law.items())
        # One copy per printed work row, at equality strengths 40 and 64.
        # Compare the actual exponential moment in rational arithmetic to d^(-.1324 J).
        for strength in (40, 64):
            changes, gain = 8*strength+2, 2*strength-2
            p, s = (changes+gain)//2, (changes-gain)//2
            moment = improved**p*worsened**s
            # Use a down-rounded integral exponent to keep the comparison rational and short.
            assert moment*d**int(F(331, 2500)*strength) < 1
            computed += 1
    return settings, computed


def adjacency(size, edges):
    graph = [[] for _ in range(size)]
    for v, w in edges:
        if v != w:
            graph[v].append(w)
            graph[w].append(v)
    return graph


def core_of(graph, active):
    remaining = set(active)
    degree = {v: sum(w in active for w in graph[v]) for v in active}
    queue = deque(v for v in active if degree[v] < 3)
    while queue:
        v = queue.popleft()
        if v not in remaining:
            continue
        remaining.remove(v)
        for w in graph[v]:
            if w in remaining:
                degree[w] -= 1
                if degree[w] == 2:
                    queue.append(w)
    return remaining


def candidates(graph, active, edges, probe):
    degree = [sum(w in active for w in nbr) for nbr in graph]
    regular = {v for v in active if len(graph[v]) == 8 and v != probe}
    unstable = sorted(v for v in regular if degree[v] < 4)
    ties = [(v, w) for v, w in edges if v in regular and w in regular and degree[v] == degree[w] == 4]
    return [(v,) for v in unstable], ties


def pack(graph, objects):
    used, moves = set(), []
    for item in objects:
        neighborhood = set(item).union(*(graph[v] for v in item))
        if used.isdisjoint(neighborhood):
            used.update(neighborhood)
            moves.append(item)
    return moves


def core_controls():
    rng = Random(669904)
    patterns = pairs = schedules = 0
    for side in (3, 4, 7, 12):
        n = side*side
        edges = mgg_edges(side)
        graph = adjacency(n, edges)
        irregular = {v for v in range(n) if len(graph[v]) < 8} | {0}
        words = range(1 << n) if n <= 9 else [rng.getrandbits(n) for _ in range(900)]
        for word in words:
            active = {j for j in range(n) if word >> j & 1}
            core = core_of(graph, active)
            assert all(sum(w in core for w in graph[v]) >= 3 for v in core)
            internal = sum(v in active and w in active for v, w in edges)
            assert 2*internal <= 4*len(active)+4*len(core)
            unstable, ties = candidates(graph, active, edges, 0)
            assert len(active) <= 15*len(unstable)+12*len(core)+F(len(ties), 2)+19*len(irregular)
            moves = pack(graph, unstable+ties)
            assert 2048*len(moves) >= len(unstable)+len(ties)
            before = sum((v in active) != (w in active) for v, w in edges)
            changed = set(active)
            for move in moves:
                if len(move) == 2:
                    u = move[0]
                    assert 2*sum(w in changed for w in graph[u]) == len(graph[u])
                    changed.remove(u)
                    pairs += 1
                v = move[-1]
                assert 2*sum(w in changed for w in graph[v]) < len(graph[v])
                changed.remove(v)
            after = sum((v in changed) != (w in changed) for v, w in edges)
            assert before-after >= 2*len(moves)
            schedules += len(moves)
            patterns += 1
    assert pairs > 100
    return patterns, pairs, schedules


def read_two():
    rng = Random(29042)
    strict = total = 0
    # Six independent bits at the vertices and edges of a triangle. Each shared input is read twice.
    for _ in range(300):
        tests = [rng.randrange(1, 256) for _ in range(3)]
        draws = []
        for raw in range(64):
            x = [(raw >> i) & 1 for i in range(6)]
            word = tuple(bool(tests[i] & (1 << (x[i]+2*x[3+i]+4*x[3+(i-1)%3]))) for i in range(3))
            draws.append(word)
        marg = [F(sum(w[i] for w in draws), 64) for i in range(3)]
        for size in (1, 2, 3):
            for selected in combinations(range(3), size):
                joint = F(sum(all(w[i] for i in selected) for w in draws), 64)
                independent = prod(marg[i] for i in selected)
                assert joint**2 <= independent
                strict += joint > independent
                total += 1
    assert strict > 100
    return total, strict


def closure_checks():
    rng = Random(80446)
    group = sorted(ball(3))
    index = {g: i for i, g in enumerate(group)}
    graph = [[index[x] for h in GENERATORS if (x := compose(h, g)) in index] for g in group]
    assert not core_of(graph, set(range(len(graph))))
    count = births = 0
    for trial in range(100):
        start = {i for i in range(len(graph)) if rng.randrange(7) < 2}
        errors = {i for i in range(len(graph)) if rng.randrange(20) == 0}
        closure = start | errors
        while True:
            new = {v for v, adj in enumerate(graph) if v not in closure and sum(w in closure for w in adj) >= 4}
            if not new:
                break
            closure.update(new)
            births += len(new)
        remaining = set(closure)
        while remaining:
            root = remaining.pop()
            pending, component = [root], {root}
            while pending:
                nxt = remaining.intersection(graph[pending.pop()])
                remaining.difference_update(nxt)
                component.update(nxt)
                pending.extend(nxt)
            assert 2*len(component & (start | errors)) >= len(component)
            assert 4*len(component & start) >= len(component) or 4*len(component & errors) >= len(component)
            count += 1
    return len(group), count, births


def graph_ball(graph, center, radius):
    sites, fresh = {center}, {center}
    for _ in range(radius):
        fresh = {w for v in fresh for w in graph[v]} - sites
        sites.update(fresh)
        if not fresh:
            break
    return sites


def precursor_marks(graph, active, radius, minimum=None):
    """Mark centers whose ball contains a connected, one-eighth-active patch."""
    minimum = max(1, radius//16) if minimum is None else minimum
    if minimum < 1 or radius < 0:
        raise ValueError("patch size must be positive and radius nonnegative")
    marked = set()
    for center in range(len(graph)):
        remaining = graph_ball(graph, center, radius)
        for first in sorted(remaining):
            patches = rooted_sets(graph, remaining, first, 8*minimum+1)
            if any(len(s) >= minimum and 8*len(active & s) >= len(s) for s, _ in patches):
                marked.add(center)
                break
            remaining.remove(first)
    return marked


def precursor_controls():
    rng = Random(923752)
    enumerations = partitions = 0
    for size in (6, 8):
        graph = adjacency(size, [(i, i+1) for i in range(size-1)]+[(0, 2), (1, 2), (3, 5)])
        for radius in (0, 1, 2):
            balls = [graph_ball(graph, v, radius) for v in range(size)]
            for minimum in (1, 3):
                masks = []
                for word in range(1, 1 << size):
                    s = {i for i in range(size) if word >> i & 1}
                    if not minimum <= len(s) <= 8*minimum+1:
                        continue
                    component = {min(s)}
                    while (expanded := component | {v for u in component for v in graph[u] if v in s}) != component:
                        component = expanded
                    if component == s:
                        masks.append((s, {v for v in range(size) if s <= balls[v]}))
                for word in range(1 << size):
                    active = {i for i in range(size) if word >> i & 1}
                    expected = set().union(*(centers for s, centers in masks if 8*len(s & active) >= len(s)))
                    assert precursor_marks(graph, active, radius, minimum) == expected
                    enumerations += 1
    for minimum in (2, 3, 6, 17):
        for _ in range(80):
            n = 8*minimum + rng.randrange(8*minimum)
            children = [[] for _ in range(n)]
            for v in range(1, n):
                parent = rng.choice([i for i in range(v) if len(children[i]) < 7])
                children[parent].append(v)
            active = set(rng.sample(range(n), (n+3)//4))
            rest, pieces = [{v} for v in range(n)], []
            for v in reversed(range(n)):
                for w in children[v]:
                    rest[v].update(rest[w])
                if len(rest[v]) >= minimum:
                    pieces.append(rest[v])
                    rest[v] = set()
            assert len(rest[0]) < minimum and sum(map(len, pieces))+len(rest[0]) == n
            assert set().union(rest[0], *pieces) == set(range(n))
            assert all(minimum <= len(s) <= 8*minimum+1 for s in pieces)
            assert all(sum(w in s for v in s for w in children[v]) == len(s)-1 for s in pieces)
            assert any(8*len(s & active) >= len(s) for s in pieces)
            partitions += 1
    return enumerations, partitions


def native_rows():
    boxes = strings = collisions = 0
    for side in (8, 12, 16, 24, 40, 64, 80):
        graph = adjacency(side**2, mgg_edges(side))
        h = side//2
        for row in (side//4, 3*side//4):
            for i in range(h):
                v, w = side*i+row, side*(i+h)+row
                assert graph[v].count(w) == 2
                assert graph[v].count(side*((i+h+1)%side)+row) >= 1
                boxes += 1
            for low in range(h-1):
                for high in range(low+2, h+1):
                    sites = {side*(i+d)+row for i in range(low, high) for d in (0, h)}
                    assert all(sum(w in sites for w in graph[v]) >= 3 for v in sites)
                    strings += 1
    group = sorted(ball(2))
    for side in (8, 11, 17, 29):
        for i, a in enumerate(group):
            for b in group[:i]:
                coefs = [x-y for x, y in zip(a[:4], b[:4])]
                if not any(coefs):
                    continue
                bound = min(gcd(abs(v), side) for v in coefs if v)*side
                delta_u, delta_v = a[4]-b[4], a[5]-b[5]
                equal = sum((coefs[0]*x+coefs[1]*y+delta_u) % side == 0 and
                            (coefs[2]*x+coefs[3]*y+delta_v) % side == 0
                            for x in range(side) for y in range(side))
                assert equal <= bound
                collisions += 1
    return boxes, strings, collisions


if __name__ == "__main__":
    budgets()
    print("Literal selector settings and rational late-vote exponential moments", votes(), flush=True)
    print("Native core patterns, scheduled tie flips and strict cut decreases", core_controls(), flush=True)
    print("Read-two bounds and cases exceeding independent products", read_two(), flush=True)
    print("Projected affine sites, closed components and fourth-neighbor births", closure_checks(), flush=True)
    print("Exact predecessor marks and dense-tree partitions", precursor_controls(), flush=True)
    print("Native antipodal pairs, stable row strings and congruence checks", native_rows(), flush=True)
