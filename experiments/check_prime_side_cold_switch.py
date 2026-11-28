"""Replay prime-grid layers, hostile terminal costs and the ordered interior coupling."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from random import Random

from cold_switch_parity_walk import SignedRound, corner_witnesses
from soft_matching_expander_first_edge import make_cloud
from two_positive_rounds_on_expander_copies import split_cloud


def directions(q, x, y, j):
    a, b = 2*y+j, 2*x+j
    return (((x+a) % q, y), ((x-a) % q, y), (x, (y+b) % q), (x, (y-b) % q))


def inside_edges(q, sites, j):
    return sum(dirs[i] in sites for x, y in sites
               for dirs in (directions(q, x, y, j),) for i in (0, 2))


def layer_controls():
    # The Mersenne prime supplies enough proven radius for distinctly different balls.
    q = 2**127-1
    radius = 0
    while 3**(8*(radius+1)+4)+1 < q:
        radius += 1
    sizes, cycles = [], Counter()
    for j in (0, 1):
        center = (-j*pow(2, -1, q)) % q
        assert inside_edges(q, {(center, center)}, j) == 2
        for dx, dy in ((1, 0), (1, 1), (1, 2), (3, 17), (32531, 87877)):
            root = ((center+dx) % q, (center+dy) % q)
            visited, current = {root}, {root}
            for _ in range(radius):
                reached = {u for x, y in current for u in directions(q, x, y, j)}
                current = reached-visited
                visited.update(current)
            excess = inside_edges(q, visited, j)-len(visited)+1
            assert 0 <= excess <= 1
            sizes.append(len(visited))
            cycles[excess] += 1
    stack = set()
    small = 0
    for anchor in ((0, 0), ((q-1)//2,)*2, (5, 9)):
        previous = {frozenset((anchor,))}
        for size in range(1, 6):
            next_sets = set()
            for group in previous:
                if group not in stack:
                    stack.add(group)
                    assert sum(inside_edges(q, group, j) for j in (0, 1)) <= 2*size+1
                    small += 1
                if size < 5:
                    for x, y in group:
                        for j in (0, 1):
                            next_sets.update(group | {v} for v in directions(q, x, y, j) if v not in group)
            previous = next_sets
    return radius, sum(sizes), dict(cycles), small


def bag_inequalities():
    checks = 0
    for total in range(1, 513):
        for full in range(total+1):
            partial = total-full
            maximum = max(0, 30*full-17*partial-32)
            assert 47*(8*(partial-full)+maximum) >= 8*(13*total-64)
            if total >= 6:
                # Integer center contribution is at least ceil((13T-64)/47).
                assert 9*(-((64-13*total)//47)) >= total
            elif (full, partial) != (1, 1):
                assert partial-full+max(0, 4*full-2*partial-2) >= 1
            checks += 1
    return checks


def native_cuts(rng):
    checked = halves = bends = 0
    for q in (19, 23, 31):
        r = q*q//35
        occurrences = 35*r
        cloud = make_cloud(occurrences)
        assert len(cloud.bags) == q*q
        base = 2*len(cloud.edges)
        half = split_cloud(cloud, 0, [(base+i, 0) for i in range(occurrences)])
        incident = [[] for _ in range(cloud.size)]
        for i, (a, b) in enumerate(cloud.edges):
            incident[a].append(2*i)
            incident[b].append(2*i+1)
        terminal = set(cloud.terminals)
        adj = [set() for _ in range(base)]
        for a, b, _ in half.edges:
            if a < base and b < base:
                adj[a].add(b)
                adj[b].add(a)
        group = {next(iter(incident[cloud.terminals[0]]))}
        for size in range(1, 65):
            candidates = set.union(*(adj[i] for i in group))-group
            if size in (1, 2, 3, 4, 7, 11, 23, 42, 64):
                selected_bags = rng.sample(cloud.bags[:20], min(1+size//8, 20))
                centers = set(v for bag in selected_bags for v in bag)
                coherent = {2*i+j for i, endpoints in enumerate(cloud.edges) for j in (0, 1)
                            if endpoints[j] in centers}
                for ones in (group, coherent, coherent ^ set(rng.sample(range(base), size))):
                    phase = bytearray(base)+bytearray([1])*occurrences
                    for i in ones:
                        phase[i] = 1
                    actual = half.cost_twice(phase)//2-occurrences
                    c = [int(2*(sum(i in ones for i in slots)+(v in terminal)) > len(slots)+(v in terminal))
                         for v, slots in enumerate(incident)]
                    extra = 0
                    for i, (a, b) in enumerate(cloud.edges):
                        left, right = phase[2*i:2*i+2]
                        path = (c[a] != left)+(left != right)+(right != c[b])
                        delta = path-(c[a] != c[b])
                        assert delta in (0, 2)
                        extra += delta//2
                    cut = sum(c[a] != c[b] for a, b in cloud.edges)
                    gain = cut-sum(c[v] for v in terminal)
                    used = sum(any(c[v] for v in bag) for bag in cloud.bags)
                    assert actual == gain+2*extra and 9*gain >= used
                    assert len(ones) <= 60*used+2*extra and 540*actual >= len(ones)
                    checked += 1
                    halves += len(ones)
                    bends += extra
            group.add(rng.choice(sorted(candidates)))
    return checked, halves, bends


def ordered_native():
    _, encoder, switch, clouds, word, _ = corner_witnesses(1)
    native = SignedRound(encoder.length, encoder.tables)
    cloud = clouds[switch]
    base = len(cloud.sites)-35
    adj = [[] for _ in cloud.sites]
    for a, b, w in cloud.edges:
        adj[a].append((b, w))
        adj[b].append((a, w))
    counts = Counter()
    for i in range(base):
        site, offset = cloud.sites[i], cloud.offsets[i]
        local = adj[i]
        for pairs in product(((0, 0), (0, 1), (1, 1)), repeat=len(local)):
            if any(j >= base and hi != 1 for (j, _), (_, hi) in zip(local, pairs)):
                continue
            upper = 0
            for (j, w), (lo, hi) in zip(local, pairs):
                word[cloud.sites[j]] = cloud.offsets[j] ^ lo
                upper += w*(1-2*hi)
            actual = native.local_costs(word, site)
            assert 2*(actual[1 ^ offset]-actual[offset]) >= upper
            counts['ordered native conditional pairs'] += 1
    return dict(counts)


def reflected_control():
    # Four interior sites and two pinned terminal fields, with independent exact matrices.
    k, eta, field = 4, F(1, 11), F(2)
    states = range(1 << k)
    def largest(x):
        return max(map(len, format(x, '04b').split('0')))
    def weight(x):
        spins = [(x >> i) & 1 for i in range(k)]
        cuts = sum(a != b for a, b in zip(spins, spins[1:]))
        return field**sum(spins)*eta**(cuts+(spins[0] != 1)+(spins[-1] != 1))
    def steps(x):
        out = Counter()
        for i in range(k):
            y = x ^ (1 << i)
            move = weight(y)/(weight(x)+weight(y))/k
            out[y] += move
            out[x] += F(1, k)-move
        return out
    allowed = {x for x in states if largest(x) <= 2}
    target = {x: weight(x)/sum(weight(y) for y in allowed) for x in allowed}
    rows = {x: steps(x) for x in states}
    reflected = {x: Counter() for x in allowed}
    for x in allowed:
        for y, p in rows[x].items():
            reflected[x][y if y in allowed else x] += p
    assert all(sum(target[x]*reflected[x][y] for x in allowed) == target[y] for y in allowed)
    current, surviving = dict(target), dict(target)
    flux = sum(target[x]*p for x in allowed for y, p in rows[x].items() if y not in allowed)
    tests = 0
    for t in range(19):
        root = lambda law: sum(p for x, p in law.items() if x & 1)
        assert root(current) <= root(target)+1-sum(surviving.values())
        assert 1-sum(surviving.values()) <= t*flux
        for law, restricted in ((current, False), (surviving, True)):
            future = Counter()
            for x, p in law.items():
                for y, move in rows[x].items():
                    if not restricted or y in allowed:
                        future[y] += p*move
            law.clear()
            law.update(future)
        tests += 1
    return len(allowed), tests, float(flux)


if __name__ == '__main__':
    print('Proved ball radius, visited labels, cycle counts, small connected sets:', layer_controls(), flush=True)
    print('Full and partial bag allocations:', bag_inequalities(), flush=True)
    print('Literal hostile cuts, marked halves, path bends:', native_cuts(Random(58463)), flush=True)
    print(ordered_native(), flush=True)
    print('Reflected states, fixed-time tests, exact per-step exit flux:', reflected_control(), flush=True)
