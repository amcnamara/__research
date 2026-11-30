"""Signed odd-cycle transversal, cubic cut construction, and exact selector controls."""

from collections import Counter
from fractions import Fraction
from math import isqrt, prod
from itertools import combinations, product
from random import Random

from private_compilation import max_flow_cut


def subsets(sites):
    for size in range(len(sites)+1):
        yield from combinations(sites, size)


def raw(word, clauses):
    return sum(sum(((word >> i) & 1) << j for j, i in enumerate(sites)) == forbidden
               for sites, forbidden in clauses)


def demands(clauses):
    coeff = Counter()
    for sites, f in clauses:
        for local in subsets(range(3)):
            key = tuple(sorted(sites[j] for j in local))
            coeff[key] += (-1)**sum((f >> j) & 1 for j in local)
    load = Counter()
    for sites, w in coeff.items():
        if len(sites) == 3:
            for pair in combinations(sites, 2):
                load[pair] += abs(w)
    edges = []
    for (i, j), w in load.items():
        a = coeff[i, j]
        if abs(a) < w:
            edges.extend(((i, j, 0), (i, j, 1)))
        elif a:
            edges.append((i, j, int(a > 0)))
    return edges


def signing(sites, edges):
    adj = {i: [] for i in sites}
    for i, j, demand in edges:
        if i in adj and j in adj:
            adj[i].append((j, demand))
            adj[j].append((i, demand))
    gauge = {}
    for i in sites:
        if i in gauge:
            continue
        queue = [i]
        gauge[i] = 0
        for v in queue:
            for u, d in adj[v]:
                value = gauge[v] ^ d
                if u not in gauge:
                    gauge[u] = value
                    queue.append(u)
                elif gauge[u] != value:
                    return None
    return gauge


def compress(n, edges, old_cover, k):
    outside = set(range(n)) - old_cover
    outside_gauge = signing(outside, edges)
    assert outside_gauge is not None
    for choices in product((-1, 0, 1), repeat=len(old_cover)):
        assigned = dict(zip(sorted(old_cover), choices))
        deleted = {i for i in old_cover if assigned[i] < 0}
        if len(deleted) > k:
            continue
        assigned = {i: v for i, v in assigned.items() if v >= 0}
        if any(assigned[i] ^ assigned[j] != d for i, j, d in edges
               if i in assigned and j in assigned):
            continue
        source, sink = 2*n, 2*n+1
        cap = [[0]*(sink+1) for _ in range(sink+1)]
        for i in outside:
            cap[2*i][2*i+1] = 1
        infinite = n+1
        for i, j, d in edges:
            if i in deleted or j in deleted:
                continue
            if i in outside and j in outside:
                cap[2*i+1][2*j] = cap[2*j+1][2*i] = infinite
            elif i in outside or j in outside:
                if j in outside:
                    i, j = j, i
                required = outside_gauge[i] ^ assigned[j] ^ d
                if required:
                    cap[2*i+1][sink] = infinite
                else:
                    cap[source][2*i] = infinite
        flow, reachable = max_flow_cut(cap, source, sink)
        if flow <= k-len(deleted):
            return deleted | {i for i in outside if 2*i in reachable and 2*i+1 not in reachable}
    return None


def pins_within(n, edges, k):
    """Delete up to k exterior sites so the remaining parity equations are consistent.

    This is signed Odd Cycle Transversal (OCT), or Group Feedback Vertex Set (GFVS) over Z/2.
    Iterative compression returns a deletion set, or None if the budget is too small.
    """
    pins = set()
    for i in range(n):
        partial = [(a, b, d) for a, b, d in edges if max(a, b) <= i]
        if signing(set(range(i+1))-pins, partial) is not None:
            continue
        pins = compress(i+1, partial, pins | {i}, k)
        if pins is None:
            return None
    return pins


def find_pins(n, edges):
    for k in range(n+1):
        pins = pins_within(n, edges, k)
        if pins is not None:
            return pins
    raise AssertionError("deleting all vertices is always feasible")


def bit_polynomial(clauses, fixed, gauge):
    poly = Counter()
    for sites, f in clauses:
        target = {site: (f >> j) & 1 for j, site in enumerate(sites)}
        if any(v != target[i] for i, v in fixed.items() if i in target):
            continue
        target = {i: v ^ gauge[i] for i, v in target.items() if i not in fixed}
        ones = [i for i, v in target.items() if v]
        zeros = [i for i, v in target.items() if not v]
        for negative in subsets(zeros):
            poly[tuple(sorted(ones+list(negative)))] += (-1)**len(negative)
    return poly


def minimum_cut_word(n, poly):
    linear = Counter({key[0]: w for key, w in poly.items() if len(key) == 1})
    pairs = Counter({key: w for key, w in poly.items() if len(key) == 2})
    next_id = n
    for key, c in list(poly.items()):
        if len(key) != 3 or not c:
            continue
        h = next_id
        next_id += 1
        w = abs(c)
        if c > 0:
            for pair in combinations(key, 2):
                pairs[pair] += w
        linear[h] += w*(1 if c > 0 else 2)
        for i in key:
            pairs[i, h] -= w
    source, sink = next_id, next_id+1
    cap = [[0]*(sink+1) for _ in range(sink+1)]
    unary = Counter({i: 2*w for i, w in linear.items()})
    for (i, j), c in pairs.items():
        assert c <= 0
        cap[i][j] += -c
        cap[j][i] += -c
        unary[i] += c
        unary[j] += c
    constant = 2*poly[()]
    for i, w in unary.items():
        if w < 0:
            constant += w
            cap[i][sink] += -w
        else:
            cap[source][i] += w
    cut, reach = max_flow_cut(cap, source, sink)
    assert (constant+cut) % 2 == 0
    return (constant+cut)//2, {i: int(i not in reach) for i in range(n)}


def solve(n, clauses):
    edges = demands(clauses)
    pins = find_pins(n, edges)
    gauge = signing(set(range(n))-pins, edges)
    assert gauge is not None
    best = None
    for bits in product((0, 1), repeat=len(pins)):
        fixed = dict(zip(sorted(pins), bits))
        val, switched = minimum_cut_word(n, bit_polynomial(clauses, fixed, gauge))
        word = sum(((fixed[i] if i in fixed else switched[i] ^ gauge[i]) << i) for i in range(n))
        assert raw(word, clauses) == val
        if best is None or val < best[0]:
            best = (val, word)
    return best[0], best[1], pins


def scan_controls():
    rng = Random(728)
    cases = words = 0
    for n in range(3, 8):
        for _ in range(20):
            clauses = [(tuple(rng.sample(range(n), 3)), rng.randrange(8))
                       for _ in range(rng.randrange(2, 18))]
            value, _, pins = solve(n, clauses)
            assert min(raw(w, clauses) for w in range(1 << n)) == value
            edges = demands(clauses)
            assert not any(signing(set(range(n))-set(p), edges) is not None
                           for k in range(len(pins)) for p in combinations(range(n), k))
            cases += 1
            words += 1 << n
    return cases, words


def native_rectangle(n, clauses, switch, pinned):
    degree = Counter(v for sites, _ in clauses for v in sites)
    dmax = max(degree.values())
    root = isqrt(dmax-1)+1
    alpha = Fraction(1, 8*root)
    all_probs = (alpha, alpha, 1-2*alpha)
    probs = {v: all_probs for v in range(n) if v not in pinned}
    pairs = Counter()
    triples = []
    partners = {v: [] for v in probs}
    for sites, f in clauses:
        fixed = [v for v in sites if v in pinned]
        forbidden = {v: f >> j & 1 for j, v in enumerate(sites)}
        if any(pinned[v] != forbidden[v] for v in fixed):
            continue
        free = [v for v in sites if v not in pinned]
        signed = {v: 1-2*(forbidden[v] ^ (switch >> v & 1)) for v in free}
        if len(free) == 2:
            i, j = free
            pairs[tuple(sorted((i, j)))] += 2*signed[i]*signed[j]
        elif len(free) == 3:
            triples.append((sites, prod(signed.values())))
            for i, j in combinations(sites, 2):
                pairs[tuple(sorted((i, j)))] += signed[i]*signed[j]
                third = next(v for v in sites if v not in (i, j))
                partners[third].append((i, j))

    def straddle(i, j):
        a, b = probs[i], probs[j]
        return a[0]*b[1] + a[1]*b[0]

    def potential():
        pair_sum = sum(c*straddle(i, j) for (i, j), c in pairs.items())
        hits = 0
        for v, roots in partners.items():
            ps = [straddle(i, j) for i, j in roots]
            hits += probs[v][2] * sum(p*prod(1-q for j, q in enumerate(ps) if i != j)
                                      for i, p in enumerate(ps))
        return Fraction(pair_sum+hits, 2)

    previous = potential()
    lower = alpha**2*(len(clauses)-3*dmax*len(pinned))
    assert previous >= lower
    colors = {}
    for v in probs:
        choices = []
        for label in range(3):
            probs[v] = tuple(int(j == label) for j in range(3))
            choices.append((potential(), label, probs[v]))
        chosen, colors[v], probs[v] = max(choices)
        assert chosen >= previous
        previous = chosen

    cs = Counter()
    for sites, coeff in triples:
        if {colors[v] for v in sites} == {0, 1, 2}:
            cs[next(v for v in sites if colors[v] == 2)] += coeff
    corner = sum((bit ^ (switch >> v & 1)) << v for v, bit in pinned.items())
    corner |= sum((value < 0) << v for v, value in cs.items())
    x = corner | sum(1 << v for v in probs if colors[v] == 0)
    y = corner | sum(1 << v for v in probs if colors[v] == 1)
    defect = raw((x & y) ^ switch, clauses) + raw((x | y) ^ switch, clauses)
    defect -= raw(x ^ switch, clauses) + raw(y ^ switch, clauses)
    assert defect >= previous and defect >= lower
    return defect


def check_linear_source():
    # The 12 lines of the affine plane F_3^2 have no repeated variable pair.
    points = list(product(range(3), repeat=2))
    ids = {p: i for i, p in enumerate(points)}
    lines = set()
    for i, j in combinations(range(9), 2):
        third = ids[tuple((-x-y) % 3 for x, y in zip(points[i], points[j]))]
        lines.add(tuple(sorted((i, j, third))))
    rng = Random(39)
    defects = []
    for _ in range(24):
        clauses = [(sites, rng.randrange(8)) for sites in sorted(lines)]
        switch = rng.randrange(512)
        defects.append(native_rectangle(9, clauses, switch, {}))
        native_rectangle(9, clauses, switch, {rng.randrange(9): rng.randrange(2)})
    return 2*len(defects), min(defects), max(defects)


def packet_clauses():
    result = [((3, 4, 5), 0)]
    for i in range(3):
        result.extend([((3+i, i, 6+i), 1), ((3+i, i, 6+i), 5)])
    return result


def check_selector():
    clauses = packet_clauses()
    for w in range(512):
        cost = int((w>>3) % 8 == 0) + sum((w>>(3+i) & 1) and not (w>>i & 1) for i in range(3))
        assert raw(w, clauses) == cost
    for old in range(8):
        assert min(raw(w, clauses) for w in range(old, 512, 8)) == (old == 0)
    checks = 0
    for old, gauge, dummy in product(range(8), repeat=3):
        a, b = next((i, j) for i, j in combinations(range(3), 2)
                    if (gauge >> i & 1) == (gauge >> j & 1))
        x, y = gauge ^ (1 << a), gauge ^ (1 << b)
        def value(s):
            return raw(old | ((s ^ gauge) << 3) | (dummy << 6), clauses)
        assert value(x & y) + value(x | y) - value(x) - value(y) == 1
        checks += 1
    return checks


def check_lp():
    atoms = 6
    weak = strong = 0
    for p in product(range(atoms+1), repeat=3):
        # Each separate implication OR can realize literal marginals by
        # covering six positions in consecutive runs on the cyclic list.
        for literal in p:
            sizes = (4, literal, 3)
            start = 0
            rows = [[] for _ in range(atoms)]
            for size in sizes:
                truth = {(start+j) % atoms for j in range(size)}
                for j, row in enumerate(rows):
                    row.append(int(j in truth))
                start += size
            assert all(any(row) for row in rows)
            assert tuple(map(sum, zip(*rows))) == sizes
        weak += 1
        feasible = {q for q in product(range(atoms+1), repeat=3)
                    if sum(q) == atoms and all(a <= b for a, b in zip(q, p))}
        assert bool(feasible) == (sum(p) >= atoms)
        strong += bool(feasible)
    return weak, strong


def check_connected():
    # Cycle core with a genuine cubic at each edge and three disjoint attachments.
    base = 8
    clauses = []
    for i in range(base):
        sites = (i, (i+1) % base, base+i)
        for f in range(8):
            x, y, z = (f >> j & 1 for j in range(3))
            clauses.extend([(sites, f)]*((1-x*y)*(1+z)))
    n = 2*base
    for i in range(3):
        a, b, c, d = range(n, n+4)
        n += 4
        clauses.append(((a, b, c), 0))
        for forbidden_pair in (1, 2):
            clauses.extend([((i, a, d), forbidden_pair), ((i, a, d), forbidden_pair+4)])
    # Hidden relabelings and signs; equality's binary rows share the dummy.
    rng = Random(91)
    labels = list(range(n))
    rng.shuffle(labels)
    gauge = rng.getrandbits(n)
    switched = [(tuple(labels[i] for i in sites),
                 f ^ sum((gauge >> i & 1) << j for j, i in enumerate(sites))) for sites, f in clauses]
    value, _, pins = solve(n, switched)
    assert (value, len(pins)) == (0, 3)
    return n, len(clauses), len(pins)


if __name__ == "__main__":
    print("Cubic cut solvers and exhaustively scored old words:", *scan_controls())
    print("Original affine-plane rectangles, unpinned minimum and maximum defect:", *check_linear_source())
    print("Selector assignments and switched lattice rectangles:", 512, check_selector())
    print("Feasible 1/6-grid marginal triples in the two LPs:", *check_lp())
    print("Hidden connected source sites, clauses, minimum pins:", *check_connected())
