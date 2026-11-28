"""Check component-gauge orbits, crossing-edge moments and expander majority events."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from math import isqrt, prod

from sampler_local_views import mgg_edges


def cut(word, edges):
    return sum(((word >> i) ^ (word >> j)) & 1 for i, j in edges)


def crossing_tree(labels, edges):
    parents = list(range(max(labels)+1))

    def root(v):
        while parents[v] != v:
            v = parents[v]
        return v

    chosen = []
    for i, j in edges:
        a, b = root(labels[i]), root(labels[j])
        if a != b:
            parents[b] = a
            chosen.append((i, j))
    assert len(chosen) == len(parents)-1
    return chosen


def torus_rows(side, edges):
    n = side**2
    labels = [i % side for i in range(n)]
    adjacency = [set() for _ in range(n)]
    boundary = Counter()
    for i, j in edges:
        if labels[i] == labels[j]:
            adjacency[i].add(j)
            adjacency[j].add(i)
        else:
            boundary.update((labels[i], labels[j]))
    for row in range(side):
        visited = {row}
        pending = [row]
        while pending:
            for j in adjacency[pending.pop()] - visited:
                visited.add(j)
                pending.append(j)
        assert len(visited) == side and 20*boundary[row] >= 9*side
    return labels, min(boundary.values())


def orbit_test(labels, edges, t):
    n, h = len(labels), max(labels)+1
    a, b = t.as_integer_ratio()
    masks = [sum(1 << i for i, group in enumerate(labels) if group == j) for j in range(h)]
    shifts = [sum(mask for included, mask in zip(bits, masks[1:]) if included)
              for bits in product((0, 1), repeat=h-1)]
    size = len(shifts)
    orbits = defaultdict(list)
    weights = []
    for word in range(1 << n):
        canonical = word
        for mask in masks[1:]:
            if word & (mask & -mask):
                canonical ^= mask
        energy = cut(word, edges)
        weights.append(a**energy * b**(len(edges)-energy))
        orbits[canonical].append(word)
    total = sum(weights)
    tree = crossing_tree(labels, edges)
    on_tree = [sum(1 << i for i, (u, v) in enumerate(tree) if ((word >> u) ^ (word >> v)) & 1)
               for word in range(1 << n)]
    projected = Counter()
    moment = 0
    root_sum = 0
    precision = 10**20
    orbit_weights = {}
    for representative, orbit in orbits.items():
        assert {representative ^ g for g in shifts} == set(orbit)
        assert {on_tree[word] for word in orbit} == set(range(size))
        mass = sum(weights[word] for word in orbit)
        square_mass = sum(weights[word]**2 for word in orbit)
        root_sum += isqrt(square_mass*precision**2)
        moment += Fraction(size*square_mass, total*mass)
        for word in orbit:
            orbit_weights[word] = mass
            projected[on_tree[word]] += weights[word]
    correlation = (1-t)/(1+t)
    projected_moment = Fraction(size*sum(m*m for m in projected.values()), total**2)
    fourier_sum = 0
    for subset in range(size):
        coefficient = Fraction(sum((-1)**((mask & subset).bit_count()) * mass
                                   for mask, mass in projected.items()), total)
        assert coefficient >= correlation**subset.bit_count()
        fourier_sum += coefficient**2
    assert fourier_sum == projected_moment
    assert (1+correlation**2)**(h-1) <= projected_moment <= moment <= size
    for g in {0, shifts[-1], shifts[len(shifts)//2]}:
        direct = sum(Fraction(size * weights[word ^ g]**2, total * orbit_weights[word])
                     for word in range(1 << n))
        assert direct == moment
    # The minimax value is a sum of square roots. Certify its position between
    # the projection bound and the fair-flip proposal with rational enclosures.
    opt_lower = Fraction(size * root_sum**2, (total*precision)**2)
    opt_upper = Fraction(size * (root_sum + len(orbits))**2, (total*precision)**2)
    assert opt_lower <= moment and opt_upper >= projected_moment
    thermal_upper = size
    for mask in masks[1:]:
        q = t**cut(mask, edges)
        thermal_upper *= (1+q*q)/(1+q)**2
    assert moment <= thermal_upper
    return moment, size, opt_lower, opt_upper


def check_deletions():
    n = 9
    edges = mgg_edges(3)
    neighbors = [set() for _ in range(n)]
    for i, j in edges:
        neighbors[i].add(j)
        neighbors[j].add(i)
    t = Fraction(1, 3)
    event_mass = Counter()
    total = 0
    for x in range(1 << n):
        weight = t**cut(x, edges)
        total += weight
        minority = x if 2*x.bit_count() <= n else ((1 << n)-1) ^ x
        remaining = {i for i in range(n) if minority & (1 << i)}
        components = []
        while remaining:
            start = min(remaining)
            remaining.remove(start)
            found = {start}
            pending = [start]
            while pending:
                fresh = neighbors[pending.pop()] & remaining
                remaining -= fresh
                found |= fresh
                pending.extend(fresh)
            components.append(sum(1 << i for i in found))
        for bits in product((0, 1), repeat=len(components)):
            family = tuple(mask for mask, use in zip(components, bits) if use)
            event_mass[family] += weight
    for family, observed in event_mass.items():
        assert observed/total <= prod(t**cut(mask, edges) for mask in family)
    return len(event_mass)


if __name__ == "__main__":
    cases = 0
    for t in (Fraction(1, 8), Fraction(1, 3), Fraction(3, 4)):
        for groups in ([0, 0, 1, 1, 2], list(range(5)), [0]*5):
            value, _, lower_opt, upper_opt = orbit_test(groups, [(i, i+1) for i in range(4)], t)
            assert value == (1+((1-t)/(1+t))**2)**max(groups)
            assert lower_opt <= value <= upper_opt
            cases += 1
    for side in (2, 3):
        edges = mgg_edges(side)
        rows, _ = torus_rows(side, edges)
        for t in (Fraction(1, 3), Fraction(3, 4), Fraction(1, 2**95)):
            for groups in (rows, list(range(side**2)), [0]*(side**2)):
                value, upper, lower_opt, upper_opt = orbit_test(groups, edges, t)
                cases += 1
                if side == 3 and groups == rows:
                    print(f"Three row components at odds {float(t):.4g}: moment / 4 = {float(value/upper):.8f}.")
                    if t == Fraction(1, 3):
                        assert upper_opt < value and upper_opt-lower_opt < Fraction(1, 10**15)
                        print(f"Optimal orbit masses give {float(lower_opt):.8f}, fair-flip moment {float(value):.8f}.")
    print(f"Verified {cases} exact orbit, Fourier projection and boundary comparisons.")
    print(f"Checked deletion for {check_deletions()} families of minority components on nine sites.")
    for side in (16, 32, 64):
        _, smallest = torus_rows(side, mgg_edges(side))
        print(f"{side} connected row components of size {side}, smallest boundary {smallest}.")
