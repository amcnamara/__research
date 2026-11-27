"""Check conflict-guided affine descent and exterior parity elimination exactly."""

from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from random import Random


def dot(mask, word):
    return (mask & word).bit_count() % 2


def clauses_at(core, rows, core_size):
    internal = []
    exterior = {}
    for scope, forbidden in rows:
        core_mask = scope & ((1 << core_size) - 1)
        outside = scope ^ core_mask
        target = 1 ^ (forbidden.bit_count() % 2)
        active = ((core ^ forbidden) & core_mask) == 0
        if outside:
            prediction = target ^ dot(core_mask, core)
            exterior.setdefault(outside, []).append((core_mask, target, prediction, active))
        else:
            internal.append((core_mask, target, active))
    return internal, exterior


def evaluate(core, rows, core_size):
    internal, exterior = clauses_at(core, rows, core_size)
    conflicts = [(mask, b) for mask, b, failed in internal if failed]
    parity = sum(dot(mask, core) != b for mask, b, _ in internal)
    energy = Fraction(parity)
    for group in exterior.values():
        predictions = [entry[2] for entry in group]
        parity += min(predictions.count(0), predictions.count(1))
        for first, second in combinations(group, 2):
            energy += Fraction(first[2] != second[2], len(group))
        positive = [entry for entry in group if entry[2] == 1 and entry[3]]
        negative = [entry for entry in group if entry[2] == 0 and entry[3]]
        for first, second in zip(positive, negative):
            conflicts.append((first[0] ^ second[0], first[1] ^ second[1]))
    assert all(dot(mask, core) != b for mask, b in conflicts)
    return conflicts, parity, energy


def rank(masks):
    basis = {}
    for mask in masks:
        while mask:
            pivot = mask.bit_length()
            if pivot not in basis:
                basis[pivot] = mask
                break
            mask ^= basis[pivot]
    return len(basis)


def projected_rank(rows, core_size):
    internal, exterior = clauses_at(0, rows, core_size)
    masks = [mask for mask, _, _ in internal]
    for group in exterior.values():
        masks.extend(a[0] ^ b[0] for a, b in combinations(group, 2))
    return rank(masks)


def audit(rows, sites, core_size, threshold):
    size = 1 << core_size
    min_raw = [len(rows)] * size
    min_parity = [len(rows)] * size
    for word in range(1 << sites):
        core = word % size
        raw = sum((word & mask) == corner for mask, corner in rows)
        wrong = sum(dot(mask, word) == corner.bit_count() % 2 for mask, corner in rows)
        min_raw[core] = min(min_raw[core], raw)
        min_parity[core] = min(min_parity[core], wrong)
    tests = []
    for core in range(size):
        conflicts, parity, energy = evaluate(core, rows, core_size)
        assert (len(conflicts), parity) == (min_raw[core], min_parity[core])
        assert energy <= parity <= 2 * energy
        tests.append(conflicts)
        for target in range(size):
            assert sum(dot(a, target) != b for a, b in conflicts) <= min_parity[target]

    @lru_cache(None)
    def success(flat):
        if not flat:
            return Fraction(0)
        conflicts = tests[flat[0]]
        if len(conflicts) < threshold:
            return Fraction(1)
        return sum(success(tuple(z for z in flat if dot(mask, z) == b))
                   for mask, b in conflicts) / len(conflicts)

    errors = min(min_parity)
    probability = success(tuple(range(size)))
    if errors < threshold:
        assert probability >= (1 - Fraction(errors, threshold)) ** projected_rank(rows, core_size)
    return probability, errors, projected_rank(rows, core_size)


def main():
    random = Random(53166)
    checks = 0
    nontrivial = 0
    for core_size, sites in ((3, 5), (4, 6), (5, 5)):
        scopes = [sum(1 << i for i in triple) for triple in combinations(range(sites), 3)
                  if sum(i >= core_size for i in triple) <= 1]
        for _ in range(70):
            rows = []
            for _ in range(random.randrange(4, 18)):
                scope = random.choice(scopes)
                rows.append((scope, scope & random.randrange(1 << sites)))
            probability, _, _ = audit(rows, sites, core_size, random.randrange(1, 5))
            nontrivial += 0 < probability < 1
            checks += 1

    for groups, corrupt in product(range(2, 10), range(3)):
        if corrupt >= groups:
            continue
        rows = []
        for j in range(groups):
            y = 1 << (4 + j)
            rows.extend(((3 | y, 0), ((3 if j < corrupt else 12) | y, y)))
        probability, errors, dimension = audit(rows, 4 + groups, 4, groups)
        assert rank(mask for mask, _ in rows) == groups + 1
        assert (dimension, errors, probability) == (1, corrupt, 1 - Fraction(corrupt, groups))
        checks += 1
    assert nontrivial > 0
    print(f"{checks} complete formula audits; {nontrivial} random trials with success strictly between zero and one")


if __name__ == "__main__":
    main()
