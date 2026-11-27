"""Check representative packings, signed closures and native resource chains."""

from collections import defaultdict
from itertools import combinations, product
from random import Random

from learning_guard_clauses_from_raw_implications import binary
from mixed_source_syndromes import ClosedSystem, bits, combine, union
from three_hole_augmentations import two_sat


PRIME = 101


def vector_wedge(vector, column):
    result = defaultdict(int)
    for support, coefficient in vector.items():
        for j, value in enumerate(column):
            if not support & (1 << j):
                odd = (support >> (j + 1)).bit_count() % 2
                result[support | (1 << j)] += (-1 if odd else 1) * value * coefficient
    return {m: c % PRIME for m, c in result.items() if c % PRIME}


def insert(basis, vector, word):
    reduced = vector.copy()
    while reduced:
        pivot = max(reduced)
        if pivot not in basis:
            inv = pow(reduced[pivot], -1, PRIME)
            normalized = {m: (v * inv) % PRIME for m, v in reduced.items()}
            basis[pivot] = normalized, vector, word
            return
        coeff = reduced[pivot]
        for m, v in basis[pivot][0].items():
            entry = (reduced.get(m, 0) - coeff * v) % PRIME
            if entry:
                reduced[m] = entry
            else:
                reduced.pop(m, None)


def root_data(system, resources):
    candidates = [i for i, a in enumerate(system.columns) if a]
    labels = [set(resources[i]) for i in candidates]
    for i, j in combinations(range(len(candidates)), 2):
        u, v = candidates[i], candidates[j]
        comparable = system.closures[u] >> v & 1 or system.closures[v] >> u & 1
        conflict = not system.valid(system.closures[u] | system.closures[v])
        assert bool(labels[i] & labels[j]) == bool(comparable or conflict)
    groups = defaultdict(int)
    for site, a in enumerate(system.columns):
        parents = tuple(k for k, root in enumerate(candidates) if system.closures[root] >> site & 1)
        groups[parents] ^= a
    additive, flags = [0] * len(labels), [0] * len(labels)
    shared = []
    for parents, a in groups.items():
        if not a:
            continue
        if any(not labels[i] & labels[j] for i, j in combinations(parents, 2)):
            flag = 1 << len(shared)
            shared.append(a)
            for i in parents:
                flags[i] |= flag
        else:
            for i in parents:
                additive[i] ^= a
    return candidates, labels, additive, flags, shared


def packing_solver(system, resources, h):
    roots, labels, additive, flags, shared = root_data(system, resources)
    d = max([1, *(len(row) for row in labels)])
    resource_names = {label for row in labels for label in row}
    next_name = max(resource_names, default=-1) + 1
    for row in labels:
        while len(row) < d:
            row.add(next_name)
            next_name += 1
    assert next_name < PRIME
    dimension = d * h
    columns = {r: [pow(r + 1, i, PRIME) for i in range(dimension)]
               for row in labels for r in row}
    levels = {(0, 0): {0: ({0: 1}, {0: 1}, 0)}}
    attainable = {0: 0}
    for length in range(1, h + 1):
        following = defaultdict(dict)
        for (syndrome, covered), basis in levels.items():
            for _, previous, word in basis.values():
                for i, row in enumerate(labels):
                    wedge = previous
                    for r in row:
                        wedge = vector_wedge(wedge, columns[r])
                    if wedge:
                        key = syndrome ^ additive[i], covered | flags[i]
                        insert(following[key], wedge, word | (1 << i))
        for (syndrome, covered), basis in following.items():
            value = syndrome ^ combine(shared, covered)
            _, _, word = next(iter(basis.values()))
            support = union(system.closures[roots[i]] for i in bits(word))
            assert len(list(bits(word))) == length
            assert system.valid(support) and combine(system.columns, support) == value
            attainable[value] = support
        levels = following
    return attainable, len(shared)


def check_roots():
    rng = Random(9403)
    for k in range(90):
        d, h, n = (1 + k % 3, 1 + k % 3, 5 + k % 4)
        resources = [set(rng.sample(range(6), rng.randrange(1, d + 1))) for _ in range(n)]
        exclusions = [(i, j) for i, j in combinations(range(n), 2) if resources[i] & resources[j]]
        columns = [rng.randrange(1 << h) for _ in range(n)]
        system = ClosedSystem(columns, [], exclusions)
        actual, t = packing_solver(system, resources, h)
        assert not t
        expected = {combine(columns, w) for w in range(1 << n) if system.valid(w)}
        assert actual.keys() == expected
    # Two large cliques are cross-compatible; their common implied bit must
    # be included exactly once. It is also selectable on its own.
    for _ in range(20):
        n, h = 9, 3
        resources = [{int(i >= 4)} for i in range(8)] + [{0, 1}]
        edges = [(i, j) for i, j in combinations(range(8), 2) if resources[i] & resources[j]]
        columns = [rng.randrange(1, 1 << h) for i in range(n)]
        system = ClosedSystem(columns, [(i, 8) for i in range(8)], edges)
        actual, t = packing_solver(system, resources, h)
        assert t == 1
        assert actual.keys() == {combine(columns, w) for w in range(1 << n) if system.valid(w)}


def check_joint_exclusions():
    labels = [1, 3, 7, 15]  # Invertible recoding of four public syndrome bits.
    resources = [{i // 8} for i in range(16)]
    columns = [labels[2 * (i // 8) + (i % 2)] for i in range(16)]
    exclusions = [(i, j) for i, j in combinations(range(16), 2) if resources[i] & resources[j]]
    actual, t = packing_solver(ClosedSystem(columns, [], exclusions), resources, 4)
    expected = {a ^ b for a in (0, *labels[:2]) for b in (0, *labels[2:])}
    assert t == 0 and actual.keys() == expected and len(expected) == 9
    for mask in range(1, 16):
        assert {(mask & s).bit_count() % 2 for s in actual} == {0, 1}


def resource_blocks(resources):
    blocks = []
    nleft, nright = len(resources), 0
    for name in sorted({x for row in resources for x in row}):
        items = [i + 1 for i, row in enumerate(resources) if name in row]
        nright += 1
        prev = nright
        for item in items:
            nleft += 1
            pin = nleft
            anchor, aux, after = nright + 1, nright + 2, nright + 3
            nright += 3
            blocks += [(pin, 1, anchor, aux), (pin, 1, anchor, -aux),
                       (pin, 1, prev, -after),
                       (item, 1, prev, anchor), (item, 1, -after, anchor)]
            prev = after
    return nleft, nright, blocks


def stretch(blocks, nleft, nright, length):
    # Exterior equality corridors, with their private guards already certified
    # active. The separate rigid-core control verifies their supply.
    output, fixed = [], {}
    for guard, target, u, v in blocks:
        ends = []
        for literal in (u, v):
            site = abs(literal)
            for _ in range(length):
                nleft += 1
                nright += 1
                output.append((nleft, 1, site, nright))
                fixed[nleft] = 1
                site = nright
            ends.append(site if literal > 0 else -site)
        output.append((guard, target, *ends))
    return output, nright, fixed


def raw_feasible(blocks, nright, pins):
    word = sum(1 << (i - 1) for i, value in pins.items() if value)
    _, clauses = binary(blocks, word, set(pins))
    return two_sat(nright, clauses) is not None


def check_native():
    resources = [{0, 1}, {0, 2}, {1, 2}, {2, 3}, {0, 4}]
    nleft, nright, blocks = resource_blocks(resources)
    stretched, nright_stretched, wires = stretch(blocks, nleft, nright, 2)
    fixed = {i: 0 for i in range(len(resources) + 1, nleft + 1)}
    assert all(not raw_feasible(blocks, nright, {i: 1}) for i in fixed)
    assert all(not raw_feasible(stretched, nright_stretched, wires | {i: 1}) for i in fixed)
    checks = 0
    for values in product((None, 0, 1), repeat=len(resources)):
        pins = {i + 1: a for i, a in enumerate(values) if a is not None}
        chosen = [i for i, a in enumerate(values) if a == 1]
        expected = all(not resources[i] & resources[j] for i, j in combinations(chosen, 2))
        assert raw_feasible(blocks, nright, fixed | pins) == expected
        assert raw_feasible(stretched, nright_stretched, wires | fixed | pins) == expected
        checks += 1
    return checks


if __name__ == "__main__":
    check_roots()
    check_joint_exclusions()
    print(f"111 syndrome images and {check_native()} compact/stretched native partial assignments passed")
