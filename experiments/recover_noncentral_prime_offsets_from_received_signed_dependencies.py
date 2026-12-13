"""Choose one bounded offset per public table by signed four-row dependencies.

No alphabet, chart, graph, error pattern, orientation, or marked word is supplied.
A declined recognition or a failed solve returns None. A successful word is
checked on the original signed input before generating either public address.
"""
from collections import Counter, defaultdict
from itertools import combinations

from compressed_public_address_on_a_verified_sat_assignment import Selector
from local_prime_equations_for_a_first_public_prism_pair import independent
from recover_a_public_pair_from_five_parallel_planes import center
from recovering_prime_labels_from_partial_public_tables import coordinates, finish


def normalize(p, f, allowed, *, minimum=17):
    """Return the inverse of the local step, choosing either orientation."""
    if p < minimum:
        return None
    counts = Counter(sum(f[x] for x in t) % p for t in allowed)
    if len(counts) == 5 and set(counts.values()) == {p*p}:
        for u in sorted(counts):
            if u and set(counts) == {i*u % p for i in range(-2, 3)}:
                return pow(u, -1, p)
    return None


def pairs(rows, p):
    """Find signed four-edge stars, splitting each set at its middle index."""
    cells = defaultdict(list)
    for i, j in combinations(range(len(rows)), 2):
        for sign in (1, -1):
            d = dict(rows[i])
            for k, v in rows[j].items():
                d[k] = (d.get(k, 0) + sign*v) % p
            key = tuple(sorted((k, x) for k, x in d.items() if x))
            if not key:
                return None
            r = 1 if 2*key[0][1] < p else -1
            if r == -1:
                key = tuple((k, p-x) for k, x in key)
            cells[key].append((i, j, r, sign*r))
    found = []
    for cell in cells.values():
        for a, b in combinations(cell, 2):
            if a[1] < b[0]:
                found.append({a[0]: a[2], a[1]: a[3], b[0]: -b[2], b[1]: -b[3]})
                if 2*len(found) > len(rows):
                    return None
    return found


def network(p, equations, groups):
    """Recover a connected graph and the exact divergence requested on it."""
    rows = [{k: v for k, v in row.items() if k} for row in equations]
    stars = pairs(rows, p)
    if not stars or len(stars)*2 != len(rows):
        return None
    ports = [[] for _ in rows]
    for i, star in enumerate(stars):
        for e in star:
            ports[e].append(i)
    if any(len(z) != 2 for z in ports):
        return None
    gauge = {0: 1}
    queue = [0]
    for i in queue:
        for e, si in stars[i].items():
            j = sum(ports[e]) - i
            sj = -gauge[i]*si*stars[j][e]
            if j not in gauge:
                gauge[j] = sj
                queue.append(j)
            elif gauge[j] != sj:
                return None
    if len(gauge) != len(stars):
        return None
    if groups != len(rows) - len(stars) + 1 or groups != len(independent(rows, p)):
        return None
    edges = []
    for e, (i, j) in enumerate(ports):
        edges.append((i, j) if gauge[i]*stars[i][e] > 0 else (j, i))
    demand = [((gauge[i]*sum(a*equations[e].get(0, 0)
                             for e, a in star.items()) + p//2) % p) - p//2
              for i, star in enumerate(stars)]
    return edges, demand


def flow(edges, demand):
    """Integral unit augmentations on edges of capacity two in either direction."""
    if sum(demand) or any(abs(t) > 8 for t in demand):
        return None
    adj = [[] for _ in demand]
    for e, (i, j) in enumerate(edges):
        adj[i].append((j, e, 1))
        adj[j].append((i, e, -1))
    need = demand.copy()
    shift = [0]*len(edges)
    for root in range(len(demand)):
        while need[root] > 0:
            prev = {root: None}
            queue = [root]
            for i in queue:
                if need[i] < 0:
                    break
                for j, e, a in adj[i]:
                    if j not in prev and a*shift[e] < 2:
                        prev[j] = i, e, a
                        queue.append(j)
            else:
                return None
            need[i] += 1
            need[root] -= 1
            while i != root:
                i, e, a = prev[i]
                shift[e] += a
    return shift


def finish_flow(clauses, chart, offsets):
    """Back-substitute a proposed bounded error vector in the public chart."""
    p, _, _, _, _, equations = chart
    if len(offsets) != len(equations) or any(abs(a) > 2 for a in offsets):
        return None
    shifted = []
    for row, u in zip(equations, offsets):
        r = dict(row)
        v = (r.pop(0, 0) - u) % p
        if v:
            r[0] = v
        shifted.append(r)
    return finish(clauses, chart, shifted)


def solve(clauses):
    clauses = tuple(map(tuple, clauses))
    chart = coordinates(clauses, retain=center, normalize=normalize)
    if chart is None:
        return None
    p, cells, _, _, _, equations = chart
    result = network(p, equations, len(cells))
    if result is None:
        return None
    edges, demand = result
    offsets = flow(edges, demand)
    return None if offsets is None else finish_flow(clauses, chart, offsets)


def proposal(clauses, sign):
    if sign not in (0, 1):
        raise ValueError("public mark")
    clauses = tuple(map(tuple, clauses))
    word = solve(clauses)
    return None if word is None else Selector(word, clauses, sign)
