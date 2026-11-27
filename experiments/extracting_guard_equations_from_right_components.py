"""Verify affine guard inference and raw decoding on native Not-2 blocks."""

from collections import defaultdict
from fractions import Fraction
from functools import cache
from random import Random

from compressing_native_right_extension_messages import reduce_equations
from order_independent_rank_of_native_switch_messages import make_checks


def parity(mask):
    return mask.bit_count() % 2


def bit(word, index):
    return (word >> index) & 1


def restrict(mask, equations):
    offset = 0
    for row, rhs in equations:
        if mask & (1 << (row.bit_length() - 1)):
            mask ^= row
            offset ^= rhs
    return mask, offset


def project(variables, equations):
    rows = [restrict(1 << v, equations)[0] for v in variables]
    return tuple(mask for mask, _ in reduce_equations((row, 0) for row in rows))


def representative(basis, signature, equations):
    # The basis is reduced and has support only on free coordinates.
    word = sum(bit(signature, j) << (r.bit_length() - 1) for j, r in enumerate(basis))
    for row, rhs in equations:
        word |= (rhs ^ parity(row & word)) << (row.bit_length() - 1)
    return word


def subword(word, sites):
    return sum(bit(word, i) << j for j, i in enumerate(sites))


def loss(blocks, a, y, raw):
    total = 0
    for guard, pole, u, v, g, h in blocks:
        active = bit(a, guard) == pole
        first, second = bit(y, u) ^ g, bit(y, v) ^ h
        total += (active + first + second == 2) if raw else (active and first != second)
    return total


class Component:
    def __init__(self, blocks):
        self.guards = sorted({block[0] for block in blocks})
        self.rights = sorted({v for block in blocks for v in block[2:4]})
        self.blocks = [(self.guards.index(i), t, self.rights.index(j), self.rights.index(k), g, h)
                       for i, t, j, k, g, h in blocks]

    @cache
    def local_losses(self, left, raw):
        return tuple(loss(self.blocks, left, y, raw) for y in range(1 << len(self.rights)))

    def supports(self, word, raw):
        return 0 in self.local_losses(subword(word, self.guards), raw)

    def fair_cost(self, word):
        active = sum(bit(word, self.guards[i]) == pole for i, pole, *_ in self.blocks)
        return Fraction(len(self.blocks) + active, 4)


def right_components(blocks):
    incident = defaultdict(list)
    for block in blocks:
        for right in block[2:4]:
            incident[right].append(block)
    unseen, parts = set(incident), []
    while unseen:
        start = min(unseen)
        sites, queue = {start}, [start]
        while queue:
            for block in incident[queue.pop()]:
                for v in block[2:4]:
                    if v not in sites:
                        sites.add(v)
                        queue.append(v)
        parts.append(Component([b for b in blocks if b[2] in sites]))
        unseen -= sites
    return parts


def closure(parts, width, raw=False, initial=()):
    equations = reduce_equations(initial)
    trace = []
    while equations is not None:
        groups = defaultdict(list)
        for part in parts:
            basis = project(part.guards, equations)
            if len(basis) <= width:
                groups[basis].append(part)
        added = []
        for basis, group in groups.items():
            good = []
            for signature in range(1 << len(basis)):
                word = representative(basis, signature, equations)
                if all(part.supports(word, raw) for part in group):
                    good.append(signature)
            if not good:
                return None, trace
            for probe in range(1, 1 << len(basis)):
                rhs = parity(good[0] & probe)
                if all(parity(p & probe) == rhs for p in good):
                    row = 0
                    for j, r in enumerate(basis):
                        if bit(probe, j):
                            row ^= r
                    added.append((row, rhs))
        updated = reduce_equations(equations + tuple(added))
        if updated == equations:
            break
        if updated is not None:
            trace.append(len(updated) - len(equations))
        equations = updated
    return equations, trace


def in_flat(x, flat):
    return flat is not None and all(parity(row & x) == rhs for row, rhs in flat)


def estimate(parts, flat, trusted):
    # Average a fixed component cost function throughout prefix conditioning.
    total = Fraction()
    for part in parts:
        basis = project(part.guards, flat)
        if part in trusted:
            for s in range(1 << len(basis)):
                word = representative(basis, s, flat)
                if not part.supports(word, raw=True):
                    total += part.fair_cost(word) / (1 << len(basis))
        else:
            mean_active = Fraction()
            for local_guard, pole, *_ in part.blocks:
                row, offset = restrict(1 << part.guards[local_guard], flat)
                mean_active += Fraction(1, 2) if row else int(offset == pole)
            total += (len(part.blocks) + mean_active) / 4
    return total


def decode(parts, n_left, flat, width):
    trusted = {p for p in parts if len(project(p.guards, flat)) <= width}
    upper = current = estimate(parts, flat, trusted)
    for i in range(n_left):
        if not restrict(1 << i, flat)[0]:
            continue
        branches = [reduce_equations(flat + ((1 << i, t),)) for t in (0, 1)]
        values = [estimate(parts, f, trusted) for f in branches]
        assert sum(values) == 2 * current
        pos = values.index(min(values))
        flat, current = branches[pos], values[pos]
    left = representative((), 0, flat)
    right = actual = 0
    for part in parts:
        costs = part.local_losses(subword(left, part.guards), raw=True)
        if part in trusted and 0 in costs:
            chosen = costs.index(0)
        else:
            # Reproduce independent fair-right conditional expectations exactly.
            assert Fraction(sum(costs), len(costs)) == part.fair_cost(left)
            candidates = list(range(len(costs)))
            for j in range(len(part.rights)):
                groups = [[y for y in candidates if bit(y, j) == t] for t in (0, 1)]
                candidates = min(groups, key=lambda ys: sum(costs[y] for y in ys))
            chosen, = candidates
        right |= sum(bit(chosen, j) << v for j, v in enumerate(part.rights))
        actual += costs[chosen]
    assert actual <= current <= upper
    return left, right, actual, upper


def negative_cycle(blocks, next_right, poles, rng):
    size = len(poles)
    for j, (guard, pole) in enumerate(poles):
        orientation = rng.randrange(2)
        blocks.append((guard, pole, next_right + j, next_right + (j + 1) % size,
                       orientation, orientation ^ (j == size - 1)))
    return next_right + size


def pair_pattern(blocks, next_right, i, a, j, b, rng):
    return negative_cycle(blocks, next_right, [(i, a), (j, b), (i, a)], rng)


def check_quotient_merger(rng):
    blocks, end = [], 0
    # First force x0=x1. Only then do the other two forbidden-pattern
    # components share a projected row space and together force x0!=x2.
    for i, a, j, b in [(0, 0, 1, 1), (0, 1, 1, 0), (0, 0, 2, 0), (1, 1, 2, 1)]:
        end = pair_pattern(blocks, end, i, a, j, b, rng)
    parts = right_components(blocks)
    for raw in (False, True):
        flat, trace = closure(parts, 2, raw)
        assert trace == [1, 1]
        assert {x for x in range(8) if in_flat(x, flat)} == {3, 4}
        assert {x for x in range(8) if all(p.supports(x, raw) for p in parts)} == {3, 4}


def check_stretched_xor(rng):
    blocks, guard, end = [], 4, 0
    for indices, rhs in make_checks():
        for pattern in range(8):
            if parity(pattern) == rhs:
                continue
            poles = []
            for j, i in enumerate(indices):
                poles.extend([(i, bit(pattern, j)), (guard, 1)])
                guard += 1
            end = negative_cycle(blocks, end, poles, rng)
    # Unary negative triangles force active spacers. Each has private rights.
    for i in range(4, guard):
        end = negative_cycle(blocks, end, [(i, 0)] * 3, rng)
    old_main, = [w for w in range(16) if all(
        sum(bit(w, i) for i in scope) % 2 == rhs for scope, rhs in make_checks())]
    old_word = ((1 << guard) - (1 << 4)) | old_main
    left_labels, right_labels = list(range(guard)), list(range(end))
    rng.shuffle(left_labels)
    rng.shuffle(right_labels)
    left_flip, right_flip = rng.getrandbits(guard), rng.getrandbits(end)
    blocks = [(left_labels[i], t ^ bit(left_flip, i), right_labels[u], right_labels[v],
               g ^ bit(right_flip, u), h ^ bit(right_flip, v)) for i, t, u, v, g, h in blocks]
    rng.shuffle(blocks)
    expected = sum(bit(old_word ^ left_flip, i) << left_labels[i] for i in range(guard))
    parts = right_components(blocks)
    assert len(parts) == 64
    flat, trace = closure(parts, 3)
    assert trace == [48, 4] and len(flat) == guard
    left, right, actual, upper = decode(parts, guard, flat, 3)
    assert left == expected and upper == actual == loss(blocks, left, right, True) == 0
    return guard, end, len(blocks)


def check_non_affine(rng):
    blocks, end = [], 0
    # x -> a -> b -> !x and !x -> c -> d -> x. Every pair scope is distinct.
    for i, a, j, b in [(0, 1, 1, 0), (1, 1, 2, 0), (2, 1, 0, 1),
                       (0, 0, 3, 0), (3, 1, 4, 0), (4, 1, 0, 0)]:
        end = pair_pattern(blocks, end, i, a, j, b, rng)
    parts = right_components(blocks)
    for p in parts:
        assert sum(0 in p.local_losses(a, True) for a in range(4)) == 3
    flat, trace = closure(parts, 2, raw=True)
    assert flat == () and not trace
    best = min(sum(min(p.local_losses(subword(x, p.guards), True)) for p in parts)
               for x in range(32))
    x, y, actual, upper = decode(parts, 5, flat, 2)
    assert upper == Fraction(9, 4) and best == 1 and loss(blocks, x, y, True) == actual
    _, _, fallback, large = decode(parts, 5, flat, 1)
    assert best <= fallback <= large and upper < large
    return upper, actual, best, large


def check_small(rng, count):
    comparisons = verified = no_support = 0
    for trial in range(count):
        n_left, n_right = rng.randrange(2, 6), rng.randrange(2, 7)
        blocks = []
        for _ in range(rng.randrange(3, 12)):
            u, v = rng.sample(range(n_right), 2)
            blocks.append((rng.randrange(n_left), rng.randrange(2), u, v,
                           rng.randrange(2), rng.randrange(2)))
        parts = right_components(blocks)
        initial = () if trial % 2 else ((rng.randrange(1, 1 << n_left), rng.randrange(2)),)
        width = trial % 4
        for raw in (False, True):
            flat, _ = closure(parts, width, raw, initial)
            valid = []
            for x in range(1 << n_left):
                if not in_flat(x, initial):
                    continue
                exact = any(loss(blocks, x, y, raw) == 0 for y in range(1 << n_right))
                assert exact == all(p.supports(x, raw) for p in parts)
                if exact:
                    valid.append(x)
                    assert in_flat(x, flat)
                comparisons += 1
            no_support += not valid
            if flat is None:
                assert not valid
                continue
            if all(len(project(p.guards, flat)) <= width for p in parts):
                # With one projected group its common table is tested exactly.
                bases = {project(p.guards, flat) for p in parts}
                if len(bases) == 1:
                    assert valid
            x, y, actual, _ = decode(parts, n_left, flat, width)
            assert in_flat(x, flat) and loss(blocks, x, y, True) == actual
            verified += 1
    return comparisons, verified, no_support


if __name__ == '__main__':
    rng = Random(15485863)
    check_quotient_merger(rng)
    guards, rights, blocks = check_stretched_xor(rng)
    upper, actual, best, fallback = check_non_affine(rng)
    comparisons, decodes, empty = check_small(rng, 120)
    print(f'Projected merger gained 1+1 ranks; relabeled {guards}-guard, {rights}-right, '
          f'{blocks}-block XOR gained 48+4 and decoded a raw witness.')
    print(f'Nonaffine six-component instance: all supports size 3/4, raw expectation bound '
          f'{upper}, decoded loss {actual}, optimum {best}, untested-rank bound {fallback}.')
    print(f'120 random instances, {comparisons} exhaustive guard support comparisons, '
          f'{decodes} verified raw decodes, {empty} empty truth tables.')
