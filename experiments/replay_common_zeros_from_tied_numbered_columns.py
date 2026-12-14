"""Use ca37's alignment. Keep a wrong split on the same signed print."""

from collections import Counter

from check_both_alignments_on_dense_signed_placements import extend
from dense_checks_on_numbered_demand_intervals import Dense, checks, columns
from joint_cover_on_reindexed_demand_checks import assignment, centered, solve
from relative_indexing_of_numbered_common_zero_kernels import align


def holds(fields, raw):
    return all(
        (row.get((), 0) + sum(a * raw[t[0]] for t, a in row.items() if t)) % q == 0
        for q, rows in fields.items()
        for row in rows
    )


def adjust(counts, modulus=None):
    """Nearest counts in [60,73] at a fixed sum (or fixed residue)."""
    total = sum(counts)
    clamped = [min(73, max(60, x)) for x in counts]
    c = sum(clamped)
    targets = range(60 * len(counts), 73 * len(counts) + 1)
    if modulus is None:
        assert total in targets
        final = total
    else:
        final = min((v for v in targets if (v - total) % modulus == 0), key=lambda v: abs(v - c))
    baseline = sum(abs(x - y) for x, y in zip(counts, clamped, strict=True))
    delta = final - c
    for i, x in enumerate(clamped):
        step = min(73 - x, max(60 - x, delta))
        delta -= step
        clamped[i] += step
    assert delta == 0 and sum(clamped) == final
    assert sum(abs(x - y) for x, y in zip(counts, clamped, strict=True)) == baseline + abs(
        final - c
    )
    return tuple(clamped)


def redistribute(fields, raw, partition):
    """Preserve each visible class sum. Only unsigned true pool names are needed."""
    from cluster_counts_before_a_common_signed_row import blocks

    classes = blocks(fields, raw.keys())
    owner = {j: k for k, c in enumerate(classes) for j, b in c}
    answer = dict(raw)
    assert Counter(j for g in partition for j in g) == Counter(raw.keys())
    assigned = [[] for _ in classes]
    for g in partition:
        (k,) = {owner[j] for j in g}
        assert len(g) == 133
        assigned[k].append(g)
    for c, gs in zip(classes, assigned, strict=True):
        sense = dict(c)
        assert any(row.get((c[0][0],), 0) % q for q, rows in fields.items() for row in rows)
        counts = [sum(raw[j] == sense[j] for j in g) for g in gs]
        targets = adjust(counts)
        for g, old, new in zip(gs, counts, targets, strict=True):
            choices = [j for j in g if (raw[j] == sense[j]) == (old > new)]
            for j in choices[: abs(old - new)]:
                answer[j] ^= 1
    return answer


def repair_costs():
    from itertools import product

    tests = cheaper = 0
    for p in product(range(134), repeat=2):
        t = sum(p)
        if not 120 <= t <= 146:
            continue
        exact = flex = None
        for mode in (None, 15):
            wanted = adjust(p, mode)
            found = sum(abs(x - y) for x, y in zip(p, wanted, strict=True))
            best = min(
                abs(a - p[0]) + abs(b - p[1])
                for a, b in product(range(60, 74), repeat=2)
                if (a + b == t if mode is None else (a + b - t) % mode == 0)
            )
            assert found == best
            if mode is None:
                exact = found
            else:
                flex = found
        tests += 1
        cheaper += int(flex < exact)
    print("Capacity repairs", tests, cheaper, flush=True)


def repeated(b):
    p = Dense({3: [(1, 1)], 5: [(1, 1)]}, b, seed=2)
    fields = p.numbered(1 - b, {})
    a = align(fields)
    assert a.centered and not a.certified_partition
    out = solve(a.checks, 2)
    raw = assignment(a.groups, out.excess)
    assert holds(fields, raw)
    x = [raw[p.ids[i]] ^ int(name < 0) for i, name in enumerate(p.mask)]
    p.controls(1 - b, x)
    counts = tuple(sum(x[i] for i in pool) for pool in p.pools)
    assert counts == (57, 76)
    partition = [[p.ids[i] for i in pool] for pool in p.pools]
    answer = redistribute(fields, raw, partition)
    changes = sum(answer[j] != raw[j] for j in raw)
    assert changes == 6 and holds(fields, answer)
    repaired = tuple(sum(answer[p.ids[j]] ^ int(p.mask[j] < 0) for j in g) for g in p.pools)
    assert repaired == (60, 73)
    print("Repeated", b, out.excess, counts, repaired, changes, flush=True)
    return extend(p, 1 - b, answer)


def whole(move, b):
    orig = columns()
    orig[5][0], orig[5][move] = orig[5][move], orig[5][0]
    p = Dense({q: checks(q, c) for q, c in orig.items()}, b)
    fields = p.numbered(1 - b, {})
    a = align(fields)
    assert a.certified_partition and a.centered and len(a.groups) == 110
    assert centered(a.groups, fields) == a.checks
    out = solve(a.checks, len(a.groups))
    assert out.uncovered == move - 1
    print("Received", move, b, a.groups[0][:3], out.uncovered, Counter(out.excess), flush=True)
    if out.excess is not None:
        raw = assignment(a.groups, out.excess)
        assert holds(fields, raw)
        _, count = extend(p, 1 - b, raw)
        assert count == 131567638


if __name__ == "__main__":
    repair_costs()
    for sign in (0, 1):
        repeated(sign)
        for move in (1, 2):
            whole(move, sign)
