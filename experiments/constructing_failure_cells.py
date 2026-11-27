"""Exact finite checks for uniform translations on affine observation cells."""

from itertools import combinations, product
from math import comb
from random import Random


def bit(x, i):
    return (x >> i) & 1


def meets(word, equations):
    return all((word & mask).bit_count() % 2 == rhs for mask, rhs in equations)


def reduce_rows(equations):
    rows = {}
    for mask, rhs in equations:
        while mask:
            pos = mask.bit_length()
            if pos not in rows:
                rows[pos] = mask, rhs
                break
            m, b = rows[pos]
            mask ^= m
            rhs ^= b
        if not mask and rhs:
            return None
    return list(rows.values())


def solve(equations):
    rows = reduce_rows(equations)
    if rows is None:
        return None
    solution = 0
    for mask, rhs in sorted(rows):
        if not meets(solution, [(mask, rhs)]):
            solution |= 1 << (mask.bit_length() - 1)
    assert meets(solution, equations)
    return solution


def repair_systems(failures, cell, wanted):
    basis = reduce_rows(cell)
    assert basis is not None
    for delta in product((0, 1), repeat=len(basis)):
        translated = [(m, c ^ d) for (m, c), d in zip(basis, delta)]
        direction = [(m, d) for (m, _), d in zip(basis, delta)]
        for j, fail in enumerate(failures):
            if solve(translated + list(fail)) is not None:
                if j in wanted:
                    break
                direction.extend((m, 0) for m, _ in fail)
        else:
            if solve(direction) is not None:
                yield direction


def rank(words):
    return len(reduce_rows((word, 0) for word in words))


def lift_clause(row):
    return tuple((1 << i, bad) for i, bad in row)


def affine_controls():
    rng = Random(81731)
    cases = directions = 0
    for n in range(3, 7):
        for _ in range(55):
            observed = rng.randrange(1 << n)
            equations = []
            for j in range(rng.randrange(3, 7)):
                ref = observed if j < 2 else rng.randrange(1 << n)
                forms = [rng.randrange(1, 1 << n) for _ in range(rng.randrange(1, 4))]
                equations.append([(m, (m & ref).bit_count() % 2) for m in forms])
            wanted = {0, 1} if rng.randrange(2) else {0}
            cell = sum((equations[j] for j in wanted), [])
            if rng.randrange(2):
                m = rng.randrange(1, 1 << n)
                cell.append((m, (m & observed).bit_count() % 2))
            inside = [s for s in range(1 << n) if meets(s, cell)]
            losses = [{j for j, f in enumerate(equations) if meets(s, f)} for s in range(1 << n)]
            direct = {t for t in range(1 << n) if all(
                not (losses[s ^ t] & wanted) and losses[s ^ t] <= losses[s] for s in inside)}
            systems = list(repair_systems(equations, cell, wanted))
            found = {t for t in range(1 << n) if any(meets(t, e) for e in systems)}
            assert direct == found
            cases += 1
            directions += len(found)
    return cases, directions


def positive_control(k):
    assert k % 3 == 0
    failure = []
    for j in range(0, k, 3):
        for (a, b), s in product(((0, 0), (1, 0), (0, 1)), (0, 1)):
            failure.append(lift_clause(((j, a), (j + 1, b), (j + 2, s))))
    systems = list(repair_systems(failure, failure[0], {0}))
    admissible = [t for t in range(1 << k) if any(meets(t, eqs) for eqs in systems)]
    assert admissible and all(t & 3 == 3 for t in admissible)

    def physical_change(t):
        w = t.bit_count()
        return k * w + w * (k - w)

    smallest = min(map(physical_change, admissible))
    retained, actions = failure[:], []
    while retained:
        for i, clause in enumerate(retained):
            feasible = next(repair_systems(retained, clause, {i}), None)
            if feasible is not None:
                actions.append((clause, solve(feasible)))
                retained.pop(i)
                break
        else:
            raise AssertionError("positive family retained a core")
    for seed in range(1 << k):
        for row, t in reversed(actions):
            if meets(seed, row):
                seed ^= t
        assert not any(meets(seed, row) for row in failure)
    assert smallest >= 2 * k
    return len(actions), smallest


def fano(indices):
    return [((indices[i], 0), (indices[(i+1) % 7], 1), (indices[(i+3) % 7], 1))
            for i in range(7)]


def majority_rows():
    pairs = list(combinations(range(3), 2))
    chains = []
    for choices in product(pairs, repeat=3):
        literals = [(3*j+i, 0) for j, pair in enumerate(choices) for i in pair]
        z = 9 + 3 * len(chains)
        chains.append((tuple(literals[:2] + [(z, 0)]),
                       ((z, 1), literals[2], (z+1, 0)),
                       ((z+1, 1), literals[3], (z+2, 0)),
                       tuple([(z+2, 1)] + literals[4:])))
    return chains


def failed(row, word):
    return all(bit(word, i) == bad for i, bad in row)


def majority_control():
    chains = majority_rows()
    n = 90
    short = [row for group in chains for row in group]
    full = short[:]
    proper_groups = [tuple([root] + list(range(n+6*root, n+6*(root+1)))) for root in range(n)]
    for group in proper_groups:
        full.extend(fano(group))
    assert len(full) == 738
    # Each printed occurrence has an opposite-polarity blocker intersecting only there.
    occurrences = {}
    scopes = [set(i for i, _ in row) for row in full]
    for i, row in enumerate(full):
        for port in row:
            occurrences.setdefault(port, []).append(i)
    for j, row in enumerate(full):
        for i, b in row:
            assert any(scopes[j] & scopes[z] == {i} for z in occurrences[i, b ^ 1])

    fixed_lifts = []
    freed = {}
    fiber_min = {}
    for shares in range(512):
        majority = tuple(((shares >> (3*i)) & 7).bit_count() >= 2 for i in range(3))
        # Tables on the four-clause paths have private independent selectors.
        choices, loss = [], 0
        for j, group in enumerate(chains):
            z = 9 + 3 * j
            scores = [sum(failed(row, shares | (u << z)) for row in group) for u in range(8)]
            loss += min(scores)
            choices.append([u for u, score in enumerate(scores) if score == 0])
        fiber_min[majority] = min(loss, fiber_min.get(majority, 28))
        if majority != (True, False, False):
            continue
        assert not loss
        model = shares | sum(options[0] << (9+3*j) for j, options in enumerate(choices))
        fixed_lifts.append(model)
        for j, options in enumerate(choices):
            z = 9 + 3*j
            for k in range(3):
                for u in options:
                    if u ^ (1 << k) in options:
                        candidate = (model & ~(7 << z)) | (u << z)
                        freed.setdefault(z+k, (candidate, candidate ^ (1 << (z+k))))
                        break
    assert all(value == (not any(bits)) for bits, value in fiber_min.items())
    assert len(fixed_lifts) == 64 and len(freed) == 81
    witnesses = fixed_lifts + [s for pair in freed.values() for s in pair]
    assert all(not any(failed(row, w) for row in full) for w in witnesses)
    base = witnesses[0]
    assert rank([w ^ base for w in witnesses]) == n

    gadget = fano(tuple(range(7)))
    valid = [w for w in range(128) if not any(failed(row, w) for row in gadget)]
    fibers = [[w for w in valid if bit(w, 0) == b] for b in (0, 1)]
    assert list(map(len, fibers)) == [28, 16]
    assert all(rank([w ^ f[0] for w in f]) == 6 for f in fibers)
    # Extending by all-zero private bits is legal at either root.
    for root, group in enumerate(proper_groups):
        initial = bit(base, root)
        for w in fibers[initial]:
            private = (w >> 1) << group[1]
            witnesses.append(base | private)
            assert all(not failed(row, base | private) for row in fano(group))
    hull = rank([w ^ base for w in witnesses])
    assert hull == 630
    return len(full), hull, len(freed)


def probe_control():
    rng = Random(7153)
    rows = fano(tuple(range(7)))
    loss = [sum(failed(row, w) << i for i, row in enumerate(rows)) for w in range(128)]
    cases = 0
    for h in range(3):
        for _ in range(12):
            masks = []
            while len(masks) < h:
                m = rng.randrange(1, 1 << 14)
                if rank(masks + [m]) > len(masks):
                    masks.append(m)
            cell = [(m, rng.randrange(2)) for m in masks]
            t = rng.randrange(1, 1 << 14)
            touched = bool(t & 127) + bool(t >> 7)
            target = max(touched - h, 0)
            new = []
            for x in range(1 << 14):
                if meets(x, cell):
                    y = x ^ t
                    new.append((loss[y & 127] & ~loss[x & 127]).bit_count()
                               + (loss[y >> 7] & ~loss[x >> 7]).bit_count())
            assert max(new) >= target and 8 * sum(new) >= target * len(new)
            cases += 1
    # Fixed affected rows have exactly independent binomial new-failure counts.
    for t in (1, 1 << 7, 321, 2221, 8193):
        selected = []
        for j in range(2):
            local = (t >> (7*j)) & 127
            if local:
                chosen = next(i for i, row in enumerate(rows)
                              if any(bit(local, v) for v, _ in row))
                selected.append((j, chosen))
        g = len(selected)
        histogram = [0] * (g + 1)
        for x in range(1 << 14):
            y = x ^ t
            newly = sum(bit(loss[(y >> (7*j)) & 127], i)
                        and not bit(loss[(x >> (7*j)) & 127], i) for j, i in selected)
            histogram[newly] += 1
        assert histogram == [(1 << 14) * comb(g, k) * 7**(g-k) // 8**g for k in range(g+1)]
    return cases


if __name__ == '__main__':
    cases, directions = affine_controls()
    deletions, physical = positive_control(6)
    clauses, dimension, selectors = majority_control()
    probes = probe_control()
    print(f'{cases} affine feedback cells matched exhaustive search, {directions} legal translations.')
    print(f'{deletions} clauses peeled; minimum first-step physical support {physical}.')
    print(f'{clauses} blocked rows, full dimension {dimension} through one old witness; '
          f'{selectors} selector directions; {probes} global-probe controls.')
