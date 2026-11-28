"""Check an exact tree boundary threshold on literal signed cubic Fano stars."""

from fractions import Fraction as F
from itertools import product

from check_cubic_fano_port_marginal import pinned_graph
from cubic_fano_port_marginal import CubicPortLaw


def doubled_ball(radius):
    if radius < 1:
        raise ValueError("positive tree radius required")
    edges, matching, matched = [], [], set()
    levels, size = [[0]], 1
    for _ in range(radius):
        lower = []
        for parent in levels[-1]:
            children = list(range(size, size+(3 if parent == 0 else 2)))
            size += len(children)
            edges.extend((parent, v) for v in children)
            lower.extend(children)
            if parent not in matched:
                matching.append((parent, children[0]))
                matched.update((parent, children[0]))
        levels.append(lower)
    leaves = levels[-1]
    edges += [(a+size, b+size) for a, b in edges]
    matching += [(a+size, b+size) for a, b in matching]
    for i, v in enumerate(leaves):
        edges.extend(((v, v+size), (v, leaves[(i+1) % len(leaves)]+size)))
        if v not in matched:
            matching.append((v, v+size))
    assert sorted(v for e in matching for v in e) == list(range(2*size))
    assert len({frozenset(e) for e in edges}) == 3*size
    return 2*size, edges, matching, levels


def tree_map(h, lam, odds, children):
    ratio = lam if odds is None else (1+lam*odds)/(lam+odds)
    return h*ratio**children


def leaf_effects():
    h = F(1, 8)
    t, lam = h*h, 2*h/(1+h*h)
    lo, hi = F(1, 6), F(15, 19)
    assert tree_map(h, lam, lo, 2) >= hi and tree_map(h, lam, hi, 2) <= lo
    large, small = tree_map(h, lam, lo, 3), tree_map(h, lam, hi, 3)
    assert large/(1+large) - small/(1+small) > F(1, 2)
    counts = 0
    for radius in (1, 2, 3):
        n, edges, matching, levels = doubled_ball(radius)
        rows, fixed, pins = pinned_graph(n, edges, matching, [-1]*len(edges), pin_ordinary=False)
        assert len(rows) == 228*n and len(pins) == 9*n
        law = CubicPortLaw(rows, fixed, pins, t)
        baseline = dict.fromkeys(law.ports, 0)
        gauge = law.weight(baseline)/lam**len(edges)
        root, leaves = law.ports[0], levels[-1]
        interior = [i for level in levels[:-1] for i in level]
        root_prob = []
        for b in (0, 1):
            masses = [F(0), F(0)]
            ports = baseline | {law.ports[i]: b for i in leaves}
            for state in product(range(2), repeat=len(interior)):
                ports.update((law.ports[i], x) for i, x in zip(interior, state))
                mass = law.weight(ports)/gauge
                equal = sum(ports[law.ports[u]] == ports[law.ports[v]] for u, v in edges)
                assert mass == h**sum(ports.values()) * lam**equal
                masses[ports[root]] += mass
                counts += 1
            incoming = None if b else F(0)
            for _ in range(radius-1):
                incoming = tree_map(h, lam, incoming, 2)
            assert masses[1]/masses[0] == tree_map(h, lam, incoming, 3)
            root_prob.append(masses[1]/sum(masses))
        assert abs(root_prob[0]-root_prob[1]) > F(1, 2)
    return counts


def algebraic_threshold():
    checks = 0
    for i, j in product(range(1, 12), repeat=2):
        c = F(i, i+j)
        h, t = c**2, c**4
        lam = 2*h/(1+t)
        total = c*(1-lam*lam)/(lam*(1+h*lam))
        pair = (lam+h)/(1+h*lam)
        # Modulo z² - total*z + pair, g(z) equals total-z.
        assert total*lam+c*lam*pair-c == pair-lam-c*lam*total == 0
        discrim = (total*total-4*pair) * lam**2*(1+h*lam)**2
        polynomial = (1-t)**4-16*t*(1+3*t)*(3+t)
        assert discrim*(1+t)**4 == h*polynomial
        assert polynomial/t**2 == (t+1/t)**2-52*(t+1/t)-156
        checks += 1
    return checks


def separated_port_bound():
    t = F(1, 8)
    lam2 = 4*t/(1+t)**2
    assert lam2 < F(4, 9)
    odds = [(1+t)**3/(8*t)*lam2**i for i in range(3)]
    det_floors = [u*v/(9*(1+u+v+lam2*u*v)**2) for u, v in product(odds, repeat=2)]
    assert min(det_floors) == F(236196, 92256025) > F(399, 400**2)
    selected = 0
    for r in range(1, 8):
        n, edges, _, _ = doubled_ball(r)
        chosen, covered = [], set()
        neighbors = [set() for _ in range(n)]
        for u, v in edges:
            neighbors[u].add(v)
            neighbors[v].add(u)
        for u, v in edges:
            if u not in covered and v not in covered:
                chosen.append((u, v))
                covered.update(neighbors[u] | neighbors[v])
        endpoints = {w for e in chosen for w in e}
        assert len(endpoints) == 2*len(chosen)
        assert len(chosen) == sum(u in endpoints and v in endpoints for u, v in edges)
        assert 12*len(chosen) >= n
        selected += len(chosen)
    return len(det_floors), selected


if __name__ == "__main__":
    print("Exact cycle discriminants:", algebraic_threshold())
    print("Literal tree-ball port masses:", leaf_effects())
    print("Port pair environments and separated edges:", *separated_port_bound())
