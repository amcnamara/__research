"""Flag population, arbitrary accepted sign events and squared wire transmissions."""

from fractions import Fraction as Q
from itertools import product
from math import prod


def terminal_spin_ratio(edges, activities, u, v):
    n = max(max(edge) for edge in edges) + 1
    mass = moment = 0
    for word in product((-1, 1), repeat=n):
        weight = prod(1 + z * word[i] * word[j] for (i, j), z in zip(edges, activities))
        mass += weight
        moment += weight * word[u] * word[v]
    return moment / mass


def sectors(edges, activities, u, v):
    even, odd = {}, {}
    for chosen in range(1 << len(edges)):
        boundary = 0
        amplitude = Q(1)
        for i, ((a, b), t) in enumerate(zip(edges, activities)):
            if chosen & (1 << i):
                boundary ^= (1 << a) ^ (1 << b)
                amplitude *= t
        if boundary == 0:
            even[chosen] = amplitude
        elif boundary == (1 << u) ^ (1 << v):
            odd[chosen] = amplitude
    return even, odd


def test_virtual_outcomes():
    tested = events = 0
    for edges in [[(0, 1), (1, 2)], [(0, 1), (1, 2), (0, 2)],
                  [(0, 1), (1, 2), (0, 1)], [(0, 1), (2, 3)]]:
        for signs in product((-1, 1), repeat=len(edges)):
            t = [Q(sign, i + 3) for i, sign in enumerate(signs)]
            even, odd = sectors(edges, t, 0, 2)
            mass0, mass1 = [sum(a*a for a in sector.values()) for sector in (even, odd)]
            r = terminal_spin_ratio(edges, [a*a for a in t], 0, 2)
            assert r == mass1 / mass0
            p = r / (1 + r)
            outcomes = []
            for mask in range(1 << len(edges)):
                a, b = [sum((-1)**((mask & key).bit_count()) * val
                            for key, val in sector.items()) for sector in (even, odd)]
                masked = [z * (-1)**((mask >> i) & 1) for i, z in enumerate(t)]
                assert b / a == terminal_spin_ratio(edges, masked, 0, 2)
                outcomes.append((a*a + b*b, 2*abs(a*b), a*a, b*b))
                tested += 1
            scale = sum(x[0] for x in outcomes)
            assert sum(x[3] for x in outcomes) == p*scale
            assert sum(x[3] for x in outcomes) == r*sum(x[2] for x in outcomes)
            for flags in range(1, 1 << len(outcomes)):
                selected = [x for i, x in enumerate(outcomes) if flags >> i & 1]
                event_mass = sum(x[0] for x in selected)
                opt = sum(x[1] for x in selected)
                assert opt*opt <= 4*p*scale*event_mass
                events += 1
    return tested, events


def parallel(z, copies):
    plus, minus = (1+z)**copies, (1-z)**copies
    return (plus-minus)/(plus+minus)


def test_paths_and_wires():
    tests = 0
    for k, s in ((2, 2), (2, 3), (4, 2)):
        edges = []
        nextsite = 2
        for _ in range(s):
            path = [0, *range(nextsite, nextsite+k-1), 1]
            nextsite += k-1
            edges.extend(zip(path, path[1:]))
        for t in (Q(-1, 3), Q(-2, 5)):
            for z in (t, t*t):
                assert terminal_spin_ratio(edges, [z]*len(edges), 0, 1) == parallel(z**k, s)
                tests += 1
    # A finite numerical separation; larger constants in the theorem set the layer threshold.
    t = Q(1, 3)**4
    assert parallel(t, 324) > Q(999, 1000)
    assert 7*parallel(t*t, 324) < Q(1, 2)
    return tests


def test_tree_reduction():
    # A frustrated core followed by a positive wire, directly summing the glued spin model.
    core = [(0, 1), (1, 2), (0, 2)]
    wire = [(2, 3), (3, 5), (2, 4), (4, 5)]
    tests = 0
    for a in (Q(-1, 3), Q(1, 9)):
        for b in (Q(-1, 3), Q(1, 9)):
            joined = terminal_spin_ratio(core+wire, [a]*3+[b]*4, 0, 5)
            first = terminal_spin_ratio(core, [a]*3, 0, 2)
            second = terminal_spin_ratio(wire, [b]*4, 2, 5)
            assert joined == first*second
            tests += 1
    return tests


if __name__ == "__main__":
    print("Virtual sign marginals and arbitrary soft-screen bounds:", *test_virtual_outcomes())
    print("Physical and squared path-sum controls:", test_paths_and_wires())
    print("Signed and positive articulation products:", test_tree_reduction())
