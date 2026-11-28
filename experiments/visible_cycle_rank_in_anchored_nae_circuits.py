"""Finite controls for cycle and anchor-path checks of NAE clause-phase circuits."""

from collections import defaultdict, deque
from fractions import Fraction
from itertools import product

from shallow_nae_clause_circuits import angles, failures


def parity(mask):
    return mask.bit_count() % 2


def row_basis(rows):
    pivots = {}
    for v in rows:
        while v:
            pivot = v.bit_length() - 1
            if pivot not in pivots:
                pivots[pivot] = v
                break
            v ^= pivots[pivot]
    return list(pivots.values())


def span(rows):
    values = [0]
    for v in rows:
        values += [x ^ v for x in values]
    return values


def local_checks(n, triples, root, depth, anchors):
    active = set(triples[root])
    clauses = {root}
    for _ in range(depth):
        clauses |= {j for j, sites in enumerate(triples) if active.intersection(sites)}
        active.update(v for j in clauses for v in triples[j])
    adj = defaultdict(list)
    ports = {}
    for j in clauses:
        for i, v in enumerate(triples[j]):
            bit = 1 << (3*j + i)
            adj[v].append((n+j, bit))
            adj[n+j].append((v, bit))
            ports[bit] = (v, n+j)
    paths = {n+root: 0}
    queue = deque(paths)
    while queue:
        v = queue.popleft()
        for u, bit in adj[v]:
            if u not in paths:
                paths[u] = paths[v] ^ bit
                queue.append(u)
    checks = [paths[v] ^ paths[u] ^ bit for bit, (v, u) in ports.items()]
    fixed = sorted(set(anchors) & active)
    checks.extend(paths[fixed[0]] ^ paths[v] for v in fixed[1:])
    basis = row_basis(checks)

    # Independently generate every signing difference from allowed vertex flips.
    switches = [sum(bit for _, bit in adj[v]) for v in adj if v not in anchors]
    gauges = set(span(row_basis(switches)))
    port_mask = sum(ports)
    differences = {z for z in range(1 << (3*len(triples))) if z & port_mask == z
                   and all(not parity(r & z) for r in basis)}
    assert gauges == differences
    return basis


def check_moment(n, triples, anchors, depth):
    m = len(triples)
    rows = row_basis(r for j in range(m) for r in local_checks(n, triples, j, depth, anchors))
    variable_ports = [sum(1 << (3*j+i) for j, sites in enumerate(triples)
                          for i, v in enumerate(sites) if v == v0) for v0 in range(n)]
    closed = [y for y in span(rows) if all(not parity(y & mask) for mask in variable_ports)]
    basis = row_basis(closed)
    pivot_count = [0]*m
    for y in basis:
        pivot_count[(y.bit_length()-1)//3] += 1
    assert max(pivot_count) <= 2

    # Group the true partition sums by their affine signing fibre, counting
    # every word. The same list is shared for both rational tilts.
    fibres = defaultdict(lambda: [0]*(m+1))
    representatives = {}
    fibre_sizes = defaultdict(int)
    for signs in range(1 << (3*m)):
        key = tuple(parity(signs & y) for y in rows)
        representatives[key] = signs
        fibre_sizes[key] += 1
        patterns = [(signs >> (3*j)) & 7 for j in range(m)]
        events = failures(n, triples, patterns)
        for column in zip(*events):
            fibres[key][sum(column)] += 1
    tests = 0
    for a in (Fraction(3, 7), Fraction(1, 2)):
        b = (3+a)/4
        rho = (1-a)/(3+a)
        factors = {y: (-rho)**sum(bool(y & (7 << (3*j))) for j in range(m)) for y in closed}
        pivot_bound = 1
        for d in pivot_count:
            pivot_bound *= 1 + ((1 << d)-1)*rho
        assert sum(abs(w) for w in factors.values()) <= pivot_bound
        for key, counts in fibres.items():
            true_mean = sum(c * a**v for v, c in enumerate(counts)) / fibre_sizes[key]
            signs = representatives[key]
            projected = sum((-1)**parity(y & signs)*factor for y, factor in factors.items())
            assert 2**n * b**m * projected == true_mean
            tests += 1
    return tests, len(rows), len(basis)


def anchored_marginals(n, triples, signs, anchors, depth):
    events = failures(n, triples, [(signs >> (3*j)) & 7 for j in range(len(triples))])
    real, imag = [1] * (1 << n), [0] * (1 << n)
    for layer in range(depth):
        for c, event in enumerate(events):
            a, b, h = angles(layer, c, False)
            for x, failed in enumerate(event):
                u, v = real[x], imag[x]
                real[x], imag[x] = (a*u-b*v, a*v+b*u) if failed else (h*u, h*v)
        for i in range(n):
            a, b, _ = angles(layer, i, True)
            for x in range(1 << n):
                if x & (1 << i):
                    continue
                y = x ^ (1 << i)
                u, v, w, z = real[x], imag[x], real[y], imag[y]
                if i in anchors:
                    # Real rotations on the anchors do not commute with X.
                    real[x], imag[x] = a*u-b*w, a*v-b*z
                    real[y], imag[y] = b*u+a*w, b*v+a*z
                else:
                    real[x], imag[x] = a*u-b*z, a*v+b*w
                    real[y], imag[y] = a*w-b*v, a*z+b*u
    weights = [u*u+v*v for u, v in zip(real, imag)]
    return tuple(Fraction(sum(w for w, bad in zip(weights, event) if bad), sum(weights))
                 for event in events)


def check_circuit(n, triples, anchors, depth):
    checks = [local_checks(n, triples, j, depth, anchors) for j in range(len(triples))]
    seen = [dict() for _ in triples]
    comparisons = 0
    for signs in range(1 << (3*len(triples))):
        for j, marginal in enumerate(anchored_marginals(n, triples, signs, anchors, depth)):
            key = tuple(parity(y & signs) for y in checks[j])
            if key in seen[j]:
                assert seen[j][key] == marginal
                comparisons += 1
            seen[j][key] = marginal
    return comparisons, max(len(set(cache.values())) for cache in seen)


if __name__ == '__main__':
    tree = (5, [(0, 1, 2), (2, 3, 4)])
    cyclic = (5, [(0, 1, 2), (0, 1, 3), (2, 3, 4)])
    duplicate = (4, [(0, 1, 2), (0, 1, 2), (0, 2, 3)])
    total = open_only = closed_cases = 0
    for (n, triples), anchors, depth in product((tree, cyclic, duplicate),
                                                 (set(), {0}, {0, 3}, {0, 1, 3}), (0, 1)):
        count, checked, closed = check_moment(n, triples, anchors, depth)
        open_only += int(checked > 0 and closed == 0)
        closed_cases += int(closed > 0)
        total += count
    assert open_only and closed_cases
    single, distinct = check_circuit(*tree, {0}, 2)
    assert distinct == 1
    multi, distinct = check_circuit(*cyclic, {0, 3}, 2)
    assert distinct > 1
    print(f"{total} exact tilted fibre means, {open_only} open-path-only layouts, "
          f"{closed_cases} layouts with closed checks")
    print(f"{single+multi} equal within-fibre anchored circuit marginals, "
          f"up to {distinct} distinct marginals across syndromes")
