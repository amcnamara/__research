"""Finite controls for gap-preserving linearization of a proper ternary SAT source."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import comb
from random import Random


def lift_rows(clauses, copies, layers):
    """Each layer supplies a clause and three permutations of its clone positions."""
    rows = []
    for j, perms in layers:
        clause = clauses[j]
        for slots in zip(*perms):
            rows.append(tuple((1 if v > 0 else -1)*((abs(v)-1)*copies + a+1)
                              for v, a in zip(clause, slots)))
    return rows


def pairs(clause):
    return tuple(combinations(sorted(map(abs, clause)), 2))


def prune(rows):
    retained, used = [], set()
    for row in rows:
        p = pairs(row)
        if used.isdisjoint(p):
            retained.append(row)
            used.update(p)
    return retained


def components(rows):
    neighbors = defaultdict(set)
    for row in rows:
        for u, v in pairs(row):
            neighbors[u].add(v)
            neighbors[v].add(u)
    free = set(neighbors)
    groups = []
    while free:
        todo = [min(free)]
        group = set(todo)
        while todo:
            for w in neighbors[todo.pop()] - group:
                group.add(w)
                todo.append(w)
        groups.append(group)
        free -= group
    return groups


def connect(rows):
    if not rows:
        return [(1, 2, 3)]
    anchors = [min(group) for group in components(rows)]
    new = max(abs(v) for row in rows for v in row) + 1
    return [*rows, *((a, b, new+i) for i, (a, b) in
                     enumerate(zip(anchors, anchors[1:])))]


def sample_lift(clauses, copies, rounds, rng):
    """Bounded random-bit printer. rng.getrandbits supplies independent fair bits."""
    if not clauses or copies < 1 or rounds < 1:
        raise ValueError("positive dimensions and a nonempty source required")
    if any(len(c) != 3 or any(type(v) is not int or not v for v in c)
           or len(set(map(abs,c))) != 3 for c in clauses):
        raise ValueError("the input needs proper signed triples")
    names = sorted({abs(v) for row in clauses for v in row})
    ix = {v: j+1 for j,v in enumerate(names)}
    clauses = [tuple(ix[abs(v)]*(1 if v>0 else -1) for v in c) for c in clauses]
    blocks = len(clauses)*rounds
    key_bits = (48*blocks*copies*copies-1).bit_length()
    lifted = []
    for j in range(len(clauses)):
        for _ in range(rounds):
            perm = []
            for _ in range(3):
                keys = [rng.getrandbits(key_bits) for _ in range(copies)]
                if len(set(keys)) != copies:
                    return [(1, 2, 3)]
                perm.append(sorted(range(copies), key=keys.__getitem__))
            lifted.extend(lift_rows(clauses, copies, [(j, perm)]))
    return connect(prune(lifted))


def fails(clause, mask):
    return all(((mask >> (abs(v)-1)) & 1) == (v<0) for v in clause)


def loss(rows, mask):
    return sum(fails(row, mask) for row in rows)


def boxes_and_swaps():
    rows = ((1, -2, 3),)
    perms = tuple(permutations(range(2)))
    all_layers = list(product(perms, repeat=3))
    expected_checks = swap_checks = 0
    for mask in range(64):
        bad = [sum(((mask >> (2*i+j)) & 1) == (v < 0) for j in range(2))
               for i, v in enumerate(rows[0])]
        target = F(bad[0]*bad[1]*bad[2], 4)
        losses = {p: loss(lift_rows(rows, 2, [(0,p)]),mask) for p in all_layers}
        assert F(sum(losses.values()), len(losses)) == target
        expected_checks += 1
        for p in all_layers:
            for i in range(3):
                other = list(p)
                other[i] = other[i][::-1]
                assert abs(losses[p]-losses[tuple(other)]) <= 2
                swap_checks += 1
    return expected_checks, swap_checks


def pruning_and_bridges():
    clauses = ((1, 2, 3), (-1, -2, -3), (-2, 3, 4))
    perms = tuple(permutations(range(2)))
    variants = tuple(product(perms, repeat=3))
    checks = bridge_checks = 0
    for j in (1, 2):
        violations = 0
        for p, q in product(variants, repeat=2):
            rows = lift_rows(clauses, 2, [(0,p),(j,q)])
            counts = Counter(edge for row in rows for edge in pairs(row))
            collisions = sum(comb(count, 2) for count in counts.values())
            violations += collisions
            clean = prune(rows)
            assert len(rows)-len(clean) <= collisions
            final = connect(clean)
            assert len(components(final)) == 1
            assert max(Counter(e for row in final for e in pairs(row)).values()) == 1
            max_site = max(abs(v) for row in clean for v in row)
            bridge_mask = sum(1 << (row[-1]-1) for row in final[len(clean):])
            for word in range(1 << max_site):
                assert loss(final, word | bridge_mask) == loss(clean, word)
                assert loss(clean, word) >= loss(rows, word)-(len(rows)-len(clean))
                bridge_checks += 1
            checks += 1
        shared = len(set(map(abs,clauses[0])) & set(map(abs,clauses[j])))
        assert F(violations, len(variants)**2) == comb(shared,2)
    return checks, bridge_checks


def constants_and_native():
    rounds = 1 << 21
    assert F(rounds,24*128**2)-3 > 2  # ln 2 < 1
    assert F(3*256,2*4096) == F(3,32)
    assert F(1,32)+F(3,32)+F(1,16) < F(1,4)
    assert F(7,64)-F(1,128)-F(1,256) > F(3,32)*(1+F(3,rounds))
    from check_sat_loss_at_five_row_junctions import clause_weight
    t = F(1,1 << 256)
    for decorated,L in ((False,18),(True,36)):
        for bits in product((0,1), repeat=3):
            h = clause_weight(bits,t,decorated)
            assert h < 8*L*(t if not any(bits) else 1)
            if any(bits):
                assert h >= L
    return 16


if __name__ == "__main__":
    print("fractional expectations and permuted-label transpositions", boxes_and_swaps())
    print("collision/deletion layouts and bridged old words", pruning_and_bridges())
    print("literal contracted table entries and constants", constants_and_native())
    source = [(1, -2, 3), (-1, -2, -3), (7, 5, 2), (7, 1, 5)]
    outputs = [sample_lift(source, 9, 3, Random(seed)) for seed in range(12)]
    assert all(len(components(out)) == 1 and
               max(Counter(e for row in out for e in pairs(row)).values()) == 1 for out in outputs)
    print("bounded-bit constructor runs and output rows", len(outputs), sum(map(len,outputs)))
