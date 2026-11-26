"""Compare guarded matching signatures with direct private choices and test torus cores."""

from itertools import combinations, product
from math import comb
from random import Random


def matching_rank(left_neighborhoods, live):
    owner = {}

    def augment(u, seen):
        for v in left_neighborhoods[u]:
            if v not in live or v in seen:
                continue
            seen.add(v)
            if v not in owner or augment(owner[v], seen):
                owner[v] = u
                return True
        return False

    for u in range(len(left_neighborhoods)):
        augment(u, set())
    return len(owner)


def compile_signature(rows, labels):
    free = {i for i, guard in enumerate(labels) if guard == 0}
    terminals = set(range(len(labels))) - free
    baseline = matching_rank(rows, free)

    def rank(s):
        return matching_rank(rows, free | set(s)) - baseline

    if baseline + rank(terminals) < len(rows):
        return [set()], []

    basis = set()
    for e in sorted(terminals):
        if rank(basis | {e}) > len(basis):
            basis.add(e)
    adjacency = {e: set() for e in terminals}
    for e in terminals - basis:
        for b in basis:
            if rank((basis - {b}) | {e}) == len(basis):
                adjacency[e].add(b)
                adjacency[b].add(e)
    todo = set(terminals)
    clauses = []
    stats = []
    while todo:
        component = set()
        queue = [todo.pop()]
        for v in queue:
            component.add(v)
            for w in adjacency[v] & todo:
                todo.remove(w)
                queue.append(w)
        d = rank(component)
        if not d:
            continue
        names = {labels[e] for e in component}

        def guard_rank(active):
            return rank({e for e in component if labels[e] in active})

        def close(active):
            r = guard_rank(active)
            return frozenset(q for q in names if guard_rank(active | {q}) == r)

        closures = {close(set())}
        queue = list(closures)
        for k in queue:
            for q in names - k:
                nxt = k | {q}
                if guard_rank(nxt) == d:
                    continue
                nxt = close(nxt)
                if nxt not in closures:
                    closures.add(nxt)
                    queue.append(nxt)
        for k in closures:
            if not any(k < other for other in closures):
                clauses.append(names - k)
        stats.append((d, len(closures)))
    return clauses, stats


def test_signatures():
    rng = Random(64361)
    total = 0
    ranks = set()
    for _ in range(400):
        n = rng.randrange(1, 6)
        t = rng.randrange(1, 8)
        b = rng.randrange(1, 5)
        labels = [rng.choice(list(range(-b, b+1))) for _ in range(t)]
        rows = [rng.sample(range(t), rng.randrange(1, min(t, 3)+1)) for _ in range(n)]
        clauses, stats = compile_signature(rows, labels)
        ranks.update(d for d, _ in stats)
        for bits in product((False, True), repeat=b):
            active = {i+1 if bit else -(i+1) for i, bit in enumerate(bits)}
            predicted = all(active & clause for clause in clauses)
            actual = any(len(set(choices)) == n and
                         all(labels[v] == 0 or labels[v] in active for v in choices)
                         for choices in product(*rows))
            assert predicted == actual
            total += 1
    return total, ranks


def test_tori():
    total = 0
    for q in range(3, 8):
        n = q*q
        rows = [{q*i+j, q*((i+1) % q)+j, q*i+(j+1) % q}
                for i in range(q) for j in range(q)]
        free = set(range(1, n))
        assert matching_rank(rows, free) == n-1
        for u in range(n):
            assert matching_rank(rows[:u] + rows[u+1:], free) == n-1
            total += 1
        for v in free:
            for a, b in combinations([i for i, row in enumerate(rows) if v in row], 2):
                rest = [row for i, row in enumerate(rows) if i not in (a, b)]
                assert matching_rank(rest, free - {v}) == n-2
                total += 1
        split = [row - {0} for row in rows]
        i = n
        for u, row in enumerate(rows):
            if 0 in row:
                split[u].add(i)
                i += 1
        labels = [0]*n + [1, -2, 3]
        signature, _ = compile_signature(split, labels)
        assert signature == [{1, -2, 3}]
    return total


def test_thresholds():
    checked = 0
    for t in range(2, 8):
        for d in range(1, t+1):
            rows = []
            for h in range(d):
                start = t + h*(t-1)
                for j in range(t):
                    row = {j}
                    if j:
                        row.add(start+j-1)
                    if j < t-1:
                        row.add(start+j)
                    rows.append(row)
            free = set(range(t, t + d*(t-1)))
            labels = list(range(1, t+1)) + [0]*len(free)
            clauses, _ = compile_signature(rows, labels)
            assert len(clauses) == comb(t, d-1)
            for mask in range(1 << t):
                live = {i for i in range(t) if mask & (1 << i)}
                assert (matching_rank(rows, free | live) == len(rows)) == (len(live) >= d)
                checked += 1
    return checked


def test_sign_elimination():
    rng = Random(70124)
    operations = [0, 0]
    comparisons = 0
    for _ in range(350):
        n = rng.randrange(1, 6)
        t = rng.randrange(1, 9)
        labels = [rng.randrange(-3, 4) for _ in range(t)]
        rows = [set(rng.sample(range(t), rng.randrange(1, min(t, 3)+1))) for _ in range(n)]
        original = [set(row) for row in rows]
        original_labels = labels.copy()
        remaining = {1, 2, 3}
        while remaining:
            free = {v for v, guard in enumerate(labels) if not guard}
            def rank(s):
                return matching_rank(rows, free | s) - matching_rank(rows, free)
            for x in sorted(remaining):
                pos = {v for v, guard in enumerate(labels) if guard == x}
                neg = {v for v, guard in enumerate(labels) if guard == -x}
                ra, rb, rab = rank(pos), rank(neg), rank(pos | neg)
                if ra == rab or rb == rab:
                    live, dead = (pos, neg) if ra == rab else (neg, pos)
                    for v in live:
                        labels[v] = 0
                    rows = [row - dead for row in rows]
                    operations[0] += 1
                elif ra <= 1 and rb <= 1:
                    merged = len(labels)
                    labels.append(0)
                    removed = pos | neg
                    rows = [(row - removed) | ({merged} if row & removed else set())
                            for row in rows]
                    operations[1] += 1
                else:
                    continue
                remaining.remove(x)
                break
            else:
                break
        for bits in product((False, True), repeat=len(remaining)):
            fixed = {x if bit else -x for x, bit in zip(sorted(remaining), bits)}
            now_live = {v for v, q in enumerate(labels) if q == 0 or q in fixed}
            reduced = matching_rank(rows, now_live) == n
            original_ok = False
            for more in product((False, True), repeat=3-len(remaining)):
                rest = sorted({1, 2, 3} - remaining)
                active = fixed | {x if bit else -x for x, bit in zip(rest, more)}
                active.add(0)
                original_ok |= any(len(set(picks)) == n and
                                   all(original_labels[v] in active for v in picks)
                                   for picks in product(*original))
            assert reduced == original_ok
            comparisons += 1
    return comparisons, operations


if __name__ == '__main__':
    count, ranks = test_signatures()
    print(f'400 blocks, {count} guard assignments, component ranks {sorted(ranks)}')
    print(f'{test_tori()} minimality checks and five nonconstant torus projections passed')
    print(f'{test_thresholds()} guarded path-expansion thresholds passed')
    print('sign elimination boundary tests and [dominated, rank-one] moves:', test_sign_elimination())
