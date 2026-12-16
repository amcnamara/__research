"""One Boolean program per public width, including empty and contradictory
sources. No dimensions of the unpacked clauses are inputs.

A deletion set only has to leave two distinct signed literals per clause
after tautologies. Its order is recovered inside the signed history.
"""

from itertools import combinations, pairwise, product
from random import Random

from writing_boolean_circuits_into_the_signed_pair_bank import (
    Packet,
    Program,
    at,
    pack,
    satisfies,
)


def tails(P, xs):
    a = [-1] * (len(xs) + 1)
    for i in reversed(range(len(xs))):
        a[i] = P.join(a[i + 1], xs[i])
    return a


def prefixes(P, xs):
    a = [-1]
    for x in xs:
        a.append(P.join(a[-1], x))
    return a


def rank(P, bits, k):
    # k rows. Row j marks exactly the j-th bit that is on, if present.
    count = [1] + [-1] * k
    rows = [[] for _ in range(k)]
    for x in bits:
        take = [P.meet(x, v) for v in count[:-1]]
        for j, b in enumerate(take):
            rows[j].append(b)
        count = [P.meet(count[0], -x)] + [
            P.join(take[j], P.meet(-x, count[j + 1])) for j in range(k)
        ]
    return rows


def layout(P):
    # Packed negative start, positive end, then literal gates.
    # The empty formula has a complementary filler in every row.
    n = P.t - 3
    B = range(n)
    slots = range(2 * n)
    var = tails(P, [P.rail(0, -1 - i) for i in range(n + 1)])[1:-1]
    fields = []
    new = []
    for r in slots:
        real = -P.meet(P.rail(r, -1), P.rail(r, 1))
        here = [
            P.meet(P.meet(active, real), P.rail(r, s * (i + 1)))
            for i, active in enumerate(var)
            for s in (-1, 1)
        ]
        fields.append(here)
        new.append(-P.some(P.rail(r, j + 1) for j in range(P.D)))
    # Number the original clauses from zero by counting negative units.
    starts = rank(P, new, n)
    flags = [P.some(v) for v in starts]
    U = []
    for j in B:
        left = prefixes(P, starts[j])[1:]
        right = prefixes(P, starts[j + 1])[1:] if j + 1 < n else [-1] * len(slots)
        belong = [P.meet(a, -b) for a, b in zip(left, right, strict=True)]
        U.append(
            [P.some(P.meet(belong[r], fields[r][l]) for r in slots) for l in slots]
        )
    return var, fields, flags, U


def clean(P, flags, M):
    return [
        P.meet(active, -P.some(P.meet(v[i], v[i + 1]) for i in range(0, len(v), 2)))
        for v, active in zip(M, flags, strict=True)
    ]


def remove(P, flags, M, k):
    # Standard three-way cover branch. All branches are *issued*, even
    # those that do not correspond to a live residual. A single success
    # suffices. Default to the leftmost choices if every leaf fails.
    n = len(M)
    V = [
        [P.meet(on, P.join(c[x], c[x + 1])) for x in range(0, 2 * n, 2)]
        for on, c in zip(flags, M, strict=True)
    ]

    def visit(delset, left):
        fresh = [[P.meet(-b, w) for b, w in zip(delset, row, strict=True)] for row in V]
        first3 = [rank(P, row, 3) for row in fresh]
        wide = [P.some(items[2]) for items in first3]
        if not left:
            return -P.some(wide), delset
        sel = rank(P, wide, 1)[0]
        branches = []
        for c in range(3):
            choose = [
                P.some(P.meet(sel[j], first3[j][c][i]) for j in range(n))
                for i in range(n)
            ]
            branches.append(
                visit(
                    [P.join(x, y) for x, y in zip(delset, choose, strict=True)],
                    left - 1,
                )
            )
        answer = branches[0][1]
        for good, v in reversed(branches):
            answer = [P.choose(good, x, y) for x, y in zip(v, answer, strict=True)]
        return P.some(b for b, _ in branches), answer

    return visit([-1] * n, k)


def used(P, row, lits):
    return P.some(P.meet(x, y) for x, y in zip(row, lits, strict=True))


def literals(x):
    return [v for a in x for v in (-a, a)]


def reaches(P, pairs, n):
    # Reflexive implication closure. A singleton is both endpoints.
    # Choose the smaller row, using any fixed lexicographic order.
    I = range(2 * n)
    reach = [
        [
            1
            if i == j
            else P.some(
                term
                for f, g in pairs
                for term in (P.meet(f[i ^ 1], g[j]), P.meet(g[i ^ 1], f[j]))
            )
            for j in I
        ]
        for i in I
    ]
    for k in I:
        reach = [
            [P.join(reach[i][j], P.meet(reach[i][k], reach[k][j])) for j in I]
            for i in I
        ]
    truth = []
    for i in range(n):
        less = -1
        for x, y in zip(reach[2 * i + 1], reach[2 * i], strict=True):
            less = P.choose(x, P.meet(y, less), P.join(y, less))
        truth.append(less)
    return truth


def act(P, flags, M, d, given):
    fixed = [P.meet(d[i // 2], v) for i, v in enumerate(literals(given))]
    pairs = []
    for row, on in zip(M, flags, strict=True):
        open_ = P.meet(on, -used(P, row, fixed))
        here = [P.meet(P.meet(v, -d[i // 2]), open_) for i, v in enumerate(row)]
        first = rank(P, here, 1)[0]
        last = rank(P, here[::-1], 1)[0][::-1]
        pairs.append((first, last))
    assignment = [
        P.choose(b, f, u)
        for b, f, u in zip(d, given, reaches(P, pairs, len(M)), strict=True)
    ]
    vals = literals(assignment)
    fails = [P.meet(on, -used(P, row, vals)) for on, row in zip(flags, M, strict=True)]
    return -P.some(fails), assignment


def witness(P, flags, M, k):
    live = clean(P, flags, M)
    ok, d = remove(P, live, M, k)
    inputs = rank(P, d, k)
    got = -1
    x = [-1] * len(M)
    for u in range(1 << k):
        pre = [
            P.some(row[i] for j, row in enumerate(inputs) if (u >> j) & 1)
            for i in range(len(M))
        ]
        yes, cand = act(P, live, M, d, pre)
        win = P.meet(-got, yes)
        x = [P.choose(win, b, a) for a, b in zip(x, cand, strict=True)]
        got = P.join(got, yes)
    return x, [ok, got] + d


def lift(P, var, fields, x):
    lits = literals(x)
    hit = [used(P, row, lits) for row in fields]
    active = [P.some(row) for row in fields]
    on = -1
    marks = []
    for a, b in zip(active, hit, strict=True):
        on = P.meet(a, P.join(on, b))
        marks.append(on)
    # In literal rows the only negative non-primary location is the next
    # rise flag. The empty clause cannot be lifted and is independently rejected.
    return [
        P.choose(
            var[j] if j < len(var) else -1,
            x[j] if j < len(x) else -1,
            P.some(P.meet(v, P.rail(r, -j - 1)) for r, v in enumerate(marks)),
        )
        for j in range(P.D)
    ]


def schedule(t, k=None):
    P = Program(t)
    k = t.bit_length() - 1 if k is None else k
    var, fields, flags, M = layout(P)
    x, debug = witness(P, flags, M, k)
    return P.seal(lift(P, var, fields, x)), debug


def typed(t):
    yield t - 3, []
    for n in range(t - 3):
        alphabet = [j * s for j in range(1, n + 1) for s in (-1, 1)]
        width = t - 3 - n
        for m in range(1, width + 1):
            for cuts in combinations(range(1, width), m - 1):
                ends = [0] + list(cuts) + [width]
                for v in product(alphabet, repeat=width - m):
                    yield (
                        n,
                        [
                            v[a - j : b - j - 1]
                            for j, (a, b) in enumerate(pairwise(ends))
                        ],
                    )


def hard(n, rows):
    # Independent exact test of the decision promised by remove.
    shape = [{abs(x) - 1 for x in c} for c in rows if not any(-x in c for x in c)]

    def visit(d, k):
        obs = next((row - d for row in shape if len(row - d) > 2), None)
        if obs is None:
            return True
        return bool(k and any(visit(d | {i}, k - 1) for i in sorted(obs)[:3]))

    return visit(set(), (n + len(rows) + sum(map(len, rows)) + 3).bit_length() - 1)


def replay(t, cases, test=True):
    P, debug = schedule(t)
    bank = Packet(P, cases)
    labels, supp = bank.compare(debug)
    if test:
        assert bank.replay(True) == labels
    good = dead = miss = 0
    for i, (n, rows) in enumerate(cases):
        H, body = pack(n, rows)
        assert P.H == H
        ans = at(labels, i)
        easy, found, *d = at(supp, i)
        assert bool(easy) == hard(n, rows)
        assert sum(d) < t.bit_length()
        if easy:
            for row in rows:
                if not any(-x in row for x in row):
                    assert len({x for x in row if not d[abs(x) - 1]}) <= 2
        assert satisfies(body, ans) == satisfies(rows, ans) == bool(found)
        if found:
            good += 1
        elif any(satisfies(rows, x) for x in product(range(2), repeat=n)):
            assert not easy
            miss += 1
        else:
            dead += 1
    print(
        "signed offsets" if test else "circuit",
        t,
        P.H,
        P.count,
        P.turns,
        len(cases),
        good,
        dead,
        miss,
        sum(isinstance(x, tuple) for x in bank.used) if test else "-",
        flush=True,
    )


def obstacle(t=34):
    # A wide clause whose unique surviving literal is in the middle
    # after the first k variables have been deleted.
    k = t.bit_length() - 1
    n = t - 3 * k - 11
    assert n >= k + 3
    wide = tuple(range(1, k + 4))

    def force(live):
        return (n, [wide] + [(-i,) for i in wide if i != live])

    yes = force(k + 2)
    near = force(k + 1)
    dead = (n + 1, yes[1][:-1] + [()])
    return [yes, near, dead]


class Rows:
    """Same forbid bits, indexed by their locations in the dense rectangle."""

    def __init__(self, P):
        self.P = P
        self.data = bytearray()

    def offset(self, key):
        i, j = key
        return (self.P.H - 2 - i) * (2 * self.P.L) + (j - self.P.B)

    def __getitem__(self, key):
        return self.data[self.offset(key)]

    def __contains__(self, key):
        return self.offset(key) < len(self.data)

    def __setitem__(self, key, pattern):
        assert self.offset(key) == len(self.data)
        self.data.append(pattern)


def lost():
    t = 34
    P, debug = schedule(t)
    cases = obstacle(t)
    bank = Packet(P, cases)
    reference, d = bank.compare(debug)
    n, rows = cases[0]
    first = 2 * P.count + 2 * (n - 1)
    assert P.command(first)[:2] == (n - 1, P.D + n - 1)
    print(
        "challenged edge", t, P.H, P.count, P.turns, first, P.command(first), flush=True
    )
    labels = bank.replay(True, Rows(P))
    assert labels == reference
    for i, (n, rows) in enumerate(cases):
        X = at(labels, i)
        ok, hit, *_ = at(d, i)
        n0, F = pack(n, rows)
        assert n0 == P.H and not ok and hit == (i == 1)
        assert satisfies(rows, X) == satisfies(F, X) == hit
        Y = [y for y in product(range(2), repeat=n) if satisfies(rows, y)]
        if i == 0:
            assert X[:n] == [0] * n and Y == [(0,) * (n - 2) + (1, 0)]
            # The prefix of labelled primary sites before and through the trial.
            for j in [n - 1, n]:
                forced = [u ^ v for u, v in zip(X[:j], Y[0][:j], strict=True)]
                assert (forced == sorted(forced)) == (j < n)
        else:
            assert bool(Y) == (i == 1)
        print("actual", i, n, len(Y), hit, X[:n], flush=True)
    print(
        "shelves",
        sum(isinstance(k, tuple) for k in bank.used),
        sum(bank.used.values()),
        flush=True,
    )


def sampled(t, R):
    rng = Random(1870 + t)
    for _ in range(R):
        n = rng.randrange(1, min(t - 4, 9) + 1)
        m = rng.randint(1, t - 3 - n)
        rows = [[] for _ in range(m)]
        for i in range(t - 3 - n - m):
            j = i if i < m else rng.randrange(m)
            rows[j].append(rng.choice([-1, 1]) * rng.randint(1, n))
        yield n, rows


if __name__ == "__main__":
    import sys

    if sys.argv[1:] == ["lost"]:
        lost()
    else:
        for t in range(3, 12):
            replay(t, list(typed(t)))
        replay(13, list(sampled(13, 1000)))
        replay(19, list(sampled(19, 600)), False)
        replay(25, list(sampled(25, 240)), False)
