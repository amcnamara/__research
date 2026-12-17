"""Local critical-row predictions with a bounded search on unhit triples."""

from collections import defaultdict
from itertools import combinations
from random import Random

from retaining_two_centres_of_the_measured_clause_overlap import old
from reading_the_genuine_word_by_signed_clause_rank import holds, address, linear
from contracting_the_unseen_choices_in_a_genuine_address_reader import columns, frame


def bit(x, i):
    return (x >> (abs(i)-1) & 1) == (i > 0)


def predict(n, f, steps):
    rows = list(dict.fromkeys(frozenset(c) for c in f))
    assert all(len(set(map(abs, c))) == 3 for c in rows)
    use = defaultdict(list)
    for j, c in enumerate(rows):
        for v in c:
            use[v].append(j)
    local = set()
    for t, cs in use.items():
        for p in cs:
            pos = {t} | {-v for v in rows[p]-{t}}
            for j in cs:
                if p != j:
                    pos.update(rows[j])
            if pos.isdisjoint(-i for i in pos):
                local.add((t, p))
    for _ in range(steps):
        ok = defaultdict(set)
        for j, c in enumerate(rows):
            for v in c:
                if (v, j) in local and all(any((-z, p) in local for p in use[-z])
                                           for z in c-{v}):
                    for z in c:
                        ok[j].add(v if z == v else -z)
        def supported(t, p):
            if any(t not in ok[j] for j in use[-t]):
                return False
            if t not in ok[p]:
                return False
            for j in use[t]:
                if j == p:
                    continue
                a, b = sorted(rows[j]-{t})
                if not any((a, i) in local and (b, h) in local and
                           not (rows[p] ^ rows[j] ^ rows[i] ^ rows[h])
                           for i in use[a] if i != j for h in use[b] if h != j):
                    return False
            return True
        local = {(t, p) for t, p in local if supported(t, p)}
    choices = {t for t, _ in local}
    return [{t for t in (i, -i) if t in choices} for i in range(1, n+1)]


def solve(n, f, steps, budget):
    opts = predict(n, f, steps)
    x = sum(1 << i for i, s in enumerate(opts) if i+1 in s)
    trials = 0

    def visit(y, left, frozen):
        nonlocal trials
        trials += 1
        for row in f:
            if not any(bit(y, i) for i in row):
                if left:
                    for j in row:
                        if abs(j) not in frozen:
                            z = visit(y ^ (1 << (abs(j)-1)), left-1, frozen | {abs(j)})
                            if z is not None:
                                return z
                return None
        return y

    ans = visit(x, budget, set())
    assert ans is None or holds(f, ans)
    return ans, trials, x, opts


def visible(n, f, x):
    # Postcheck a small deletion, never passed to solve.
    for r in range(5):
        for names in combinations(range(1, n+1), r):
            u = set(range(1, n+1))-set(names)
            rem = [c for c in f if all(abs(i) in u or not bit(x, i) for i in c)]
            cols = columns(n, rem)
            if len(frame(cols[v] for i in u for v in [i, -i])) == n-r:
                return names
    return None


def run():
    for layers in [3, 8, 16, 32, 64]:
        n, f = old(layers)
        a, calls, x, opts = solve(n, f, 2, 16)
        assert a is not None and holds(f, a)
        assert all(not c or any(bit(a, v) for v in c) for c in opts)
        counts = [sum(len(s) == j for s in opts) for j in range(3)]
        assert counts == [16, n-16, 0]
        print(layers, n, counts, (x ^ a).bit_count(), calls, flush=True)
        if layers == 3:
            rng = Random(4101)
            masks = [[rng.getrandbits(n+1) for _ in range(5)] for _ in range(5)]
            z = address(a, [linear(row, 31) for row in masks])
            assert z == 24 and a == 74229306
            print("first deletion", visible(n, f, a), "word", a, "forecast", z)
            for d in range(3):
                b, cost, start, opts = solve(n, f, d, 22)
                assert b == a
                print(d, [sum(len(s) == j for s in opts) for j in range(3)],
                      cost, (b ^ start).bit_count())


if __name__ == "__main__":
    run()
