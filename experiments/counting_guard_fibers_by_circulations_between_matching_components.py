"""Exact guard-face parity via allowed matching edges and a GF(4) phase sum."""
from itertools import product
from random import Random

from isolated_words_from_private_linear_fibers import (
    combine, flatten, invertible, outer, unflatten,
)
from isolated_private_fibers_from_extreme_determinant_coefficients import factors


class Components:
    def __init__(self, n):
        self.parent = list(range(n))

    def root(self, a):
        while self.parent[a] != a:
            self.parent[a] = self.parent[self.parent[a]]
            a = self.parent[a]
        return a

    def join(self, a, b):
        a, b = self.root(a), self.root(b)
        self.parent[b] = a
        return a != b


def allowed_edges(adj):
    n = len(adj)
    def exists(edge=None):
        fixed = edge[0] if edge else -1
        owner = {edge[1]: fixed} if edge else {}
        def augment(i, seen):
            for j in adj[i] - seen:
                if j in seen:
                    continue
                seen.add(j)
                if j not in owner or (owner[j] != fixed and augment(owner[j], seen)):
                    owner[j] = i
                    return True
            return False
        return all(augment(i, set()) for i in range(n) if i != fixed)
    if not exists():
        return None
    return {(i, j) for i, cols in enumerate(adj) for j in cols if exists((i, j))}


# GF(4) with alpha^2=alpha+1 and nonzero elements 1,alpha,alpha+1.
MUL = ((0, 0, 0, 0), (0, 1, 2, 3), (0, 2, 3, 1), (0, 3, 1, 2))
INV = (0, 1, 3, 2)


def determinant(matrix):
    a = [row[:] for row in matrix]
    n = len(a)
    value = 1
    for j in range(n):
        pivot = next((i for i in range(j, n) if a[i][j]), None)
        if pivot is None:
            return 0
        a[j], a[pivot] = a[pivot], a[j]
        unit = a[j][j]
        value = MUL[value][unit]
        for i in range(j + 1, n):
            scale = MUL[a[i][j]][INV[unit]]
            if scale:
                for k in range(j, n):
                    a[i][k] ^= MUL[scale][a[j][k]]
    return value


class GuardFaces:
    def __init__(self, n, base, groups):
        self.n = n
        self.groups = groups
        self.ports = []
        names = []
        for i, group in enumerate(groups):
            self.ports.append(list(range(n + len(names), n + len(names) + len(group))))
            names.extend([i] * len(group))
        self.names = names
        size = n + len(names)
        adj = [set() for _ in range(size)]
        for i, row in enumerate(unflatten(base, n, n)):
            adj[i].update(j for j in range(n) if row >> j & 1)
        for ports, group in zip(self.ports, groups):
            for j, (u, v) in zip(ports, group):
                adj[j].add(j)
                adj[j].update(k for k in range(n) if v >> k & 1)
                for k in range(n):
                    if u >> k & 1:
                        adj[k].add(j)
        self.allowed = allowed_edges(adj)
        self.width = 0
        if self.allowed is None:
            return
        self.active = [len(js) >= 2 and all((j, j) in self.allowed for j in js) for js in self.ports]
        comp = Components(2 * size + len(groups))
        for r, c in self.allowed:
            comp.join(r, size+c)
        chords = []
        for i, js in enumerate(self.ports):
            if self.active[i]:
                for j in js:
                    if not comp.join(j, 2*size+i):
                        chords.append(j)
        self.blocks = []
        for root in {comp.root(i) for i in range(size)}:
            rows = [r for r in range(size) if comp.root(r) == root]
            cols = [c for c in range(size) if comp.root(c+size) == root]
            cycles = [j for j in chords if comp.root(j) == root]
            assert len(rows) == len(cols)
            self.blocks.append((rows, cols, cycles))
            self.width = max(self.width, len(cycles))

    def count(self, pins):
        if self.allowed is None or any(not g and p == -1 for g, p in zip(self.groups, pins)):
            return 0
        retained = set(self.allowed)
        phases = []
        for i, (pin, ports) in enumerate(zip(pins, self.ports)):
            if pin == 0:
                retained.difference_update((r, j) for j in ports for r in range(self.n))
            if pin == -1 and len(ports) == 1:
                retained.discard((ports[0], ports[0]))
            if pin == -1 and self.active[i]:
                phases.extend(zip(ports, ports[1:] + ports[:1]))
        answer = 1
        for rows, cols, chords in self.blocks:
            total = 0
            for values in product((1, 2, 3), repeat=len(chords)):
                z = dict(zip(chords, values))
                data = {e: 1 for e in retained}
                for a, b in phases:
                    data[a, b] = MUL[z.get(a, 1)][INV[z.get(b, 1)]]
                total ^= determinant([[data.get((r, c), 0) for c in cols] for r in rows])
            answer = MUL[answer][total]
        assert answer in (0, 1)
        return answer


def check_all(n, base, groups):
    f = GuardFaces(n, base, groups)
    updates = [combine([outer(u, v, n) for u, v in group], (1 << len(group))-1) for group in groups]
    guards = len(groups)
    values = [invertible(unflatten(base ^ combine(updates, g), n, n)) for g in range(1 << guards)]
    for pins in product((-1, 0, 1), repeat=guards):
        truth = sum(value for g, value in enumerate(values)
                    if all(p < 0 or (g >> i & 1) == p for i, p in enumerate(pins))) % 2
        assert f.count(pins) == truth
    return 3**guards, f.width


def star(k, secret):
    n = k + 1
    diagonal = [1 ^ (secret.bit_count() % 2)] + [1 ^ (secret >> i & 1) for i in range(k)]
    base = flatten([x << j for j, x in enumerate(diagonal)], n)
    groups = [[(1, 1), (1 << (j+1), 1 << (j+1))] for j in range(k)]
    faces = GuardFaces(n, base, groups)
    assert faces.width == 0
    assert faces.count([-1] * k) == 1
    recovered = 0
    for i in range(k):
        pins = [-1] * k
        pins[i] = 1
        recovered |= faces.count(pins) << i
    assert recovered == secret
    return recovered


def main():
    rng = Random(985628)
    queries = 0
    widths = set()
    for n, k, repetitions in [(2, 2, 25), (3, 3, 20), (4, 2, 20)]:
        for _ in range(repetitions):
            base = rng.getrandbits(n*n)
            updates = [factors(rng.getrandbits(n*n), n) for _ in range(k)]
            count, width = check_all(n, base, updates)
            queries += count
            widths.add(width)
    # Constant and zero-rank groups, two connected components, and a rank-three guard.
    for n, base, groups in [
        (2, 0, [[], [(1, 1), (2, 2)]]),
        (4, flatten([1, 2, 4, 8], 4), [[(1, 1), (2, 2)], [(4, 4), (8, 8)]]),
        (3, 0, [[(1, 1), (2, 2), (4, 4)]])
    ]:
        count, width = check_all(n, base, groups)
        queries += count
        widths.add(width)
    for k in (5, 12, 23):
        word = rng.getrandbits(k)
        assert star(k, word) == word
    print(f"{queries} exact face queries, maximum component cycle ranks {sorted(widths)}.")
    print("Three forest computations recovered the 5-, 12- and 23-bit isolated guard words.")


if __name__ == '__main__':
    main()
