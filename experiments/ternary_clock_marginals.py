"""Finite clock gadgets, exact Fibonacci replication and physical mask transfer."""

from collections import Counter
from itertools import combinations, product

from sparse_uniform_packings import three_colorable


def power_arcs(d):
    vertices = list(product(range(3), repeat=d))
    lookup = {v: i for i, v in enumerate(vertices)}
    return vertices, [(i, lookup[tuple((x+s) % 3 for x, s in zip(v, step))])
                      for i, v in enumerate(vertices) for step in product(range(2), repeat=d) if any(step)]


def clock(m):
    vertices, arcs = power_arcs(m)
    lookup = {v: i for i, v in enumerate(vertices)}
    s, t, b = [lookup[(i,)*m] for i in range(3)]
    constraints = {(u, v, a, (a-1) % 3) for u, v in arcs for a in range(3)}
    constraints.add((s, t, 0, 0))
    eqs = [({0}, {1})] + [({i, i+1}, {i+2}) for i in range(m-2)]
    def event(values):
        return lookup[tuple(int(j in values) for j in range(m))]
    for j, (left, right) in enumerate(eqs):
        z = len(vertices)+j
        for a in range(3):
            constraints.add((s, z, a, (a-1) % 3))
            u = event(right if a == 1 else left)
            constraints.update(((u, z, a, (a+1) % 3), (u, z, (a+1) % 3, a)))
    regs = len(vertices)+len(eqs)
    edges = {tuple(sorted((3*u+a, 3*v+c))) for u, v, a, c in constraints if 3*u+a != 3*v+c}
    edges |= {(3*u+a, 3*u+c) for u in range(regs) for a, c in combinations(range(3), 2)}
    assert len([e for e in edges if e[0] % 3 == e[1] % 3]) == 1
    fib = [1, 1]
    while len(fib) < m:
        fib.append(fib[-1]+fib[-2])
    target = sum(fib)
    atoms = []
    for a, j in product(range(3), range(m)):
        word = [(a+v[j]) % 3 for v in vertices]
        word += [(a+int(j in (right if a == 1 else left))) % 3 for left, right in eqs]
        assert all((word[u], word[v]) != (aa, cc) for u, v, aa, cc in constraints)
        atoms.append(({3*i+k for i, k in enumerate(word)}, fib[j]))
    assert all(sum(w for pack, w in atoms if i in pack) == target for i in range(3*regs))
    masks = [sum(1 << j for j, (pack, _) in enumerate(atoms) if i in pack) for i in range(3*regs)]
    all_mask = (1 << len(atoms))-1
    weights = [w for _, w in atoms]
    def mass(mask):
        return sum(w for j, w in enumerate(weights) if mask & (1 << j))
    adjacency = {}
    for i, j in edges:
        assert not (masks[i] & masks[j])
        assert mass(all_mask ^ (masks[i] | masks[j])) == target
        adjacency[i], adjacency[j] = j, i
    for i, near in adjacency.items():
        terminal, helper = masks[i], masks[near]
        third = all_mask ^ (terminal | helper)
        assert mass(terminal) == mass(helper) == mass(third) == target
        assert not (terminal & helper or terminal & third or helper & third)
    if m == 2:
        assert not three_colorable(3*regs, list(edges))
    return regs, len(edges), target


def replication():
    tests = 0
    for m in range(2, 7):
        fib = [1, 1]
        while len(fib) < m:
            fib.append(fib[-1]+fib[-2])
        for k in range(1, 3*sum(fib)+1):
            # Distinctly solve the integer recurrence by bounding the first entry.
            found = False
            for i in range(k+1):
                a = [i, i]
                while len(a) < m:
                    a.append(sum(a[-2:]))
                found |= sum(a) == k
            assert found == (k % sum(fib) == 0)
            tests += 1
    return tests


if __name__ == '__main__':
    vertices, arcs = power_arcs(2)
    candidates = set(product(range(3), repeat=len(vertices)))
    for i, j in arcs:
        candidates = {w for w in candidates if (w[j]-w[i]) % 3 <= 1}
    allowed = {(c,)*len(vertices) for c in range(3)}
    allowed |= {tuple((c+v[j]) % 3 for v in vertices) for c, j in product(range(3), range(2))}
    assert candidates == allowed
    print('All 19683 binary operations reduced to', len(candidates), 'homomorphisms')
    print('registers, edges, least replication', [clock(m) for m in (2, 3, 4)])
    print('integer law decisions', replication())
