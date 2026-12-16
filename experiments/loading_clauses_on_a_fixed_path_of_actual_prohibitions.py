"""Generate a single schedule per width, without a source or a candidate.
Check it using projections of fresh canonical trials. All size parameters
and indices follow SafeFind.Padding.pack on arbitrary ordered triples.
"""

from itertools import pairwise, product
from random import Random

from reading_one_bit_from_the_current_signed_pair_bank import (
    ONE,
    ZERO,
    Choice,
    Plan,
    pack,
    run,
    satisfies,
    source,
    terminal,
)


class Gates:
    def __init__(self, t):
        self.bound = t + t * t
        self.table = Plan(t, self.bound)
        self.values = {}
        self.blocks = []

    def meet(self, x, y):
        if x == y or y == ONE:
            return x
        if x == ONE:
            return y
        if x == ZERO or y == ZERO or x == ~y:
            return ZERO
        # Constant labels on the middle and both neighbours make each
        # command inspect at most one bit, including the later joins.
        key = frozenset((x, y))
        if key not in self.values:
            i, j, k = [self.table.site() for _ in range(3)]
            b = [(i, x), (j, ZERO), (k, ~y)]
            self.table.edge(b[0], b[1])
            self.table.edge(b[1], b[2])
            self.blocks.append(b)
            self.values[key] = Choice(("trial", k, -1))
        return self.values[key]

    def join(self, x, y):
        return ~self.meet(~x, ~y)

    def some(self, L):
        a = ZERO
        for b in L:
            a = self.join(a, b)
        return a

    def pre(self, L):
        v = [ZERO]
        for x in L:
            v.append(self.join(v[-1], x))
        return v

    def post(self, L):
        return self.pre(reversed(L))[::-1]

    def seal(self, out):
        self.table.assemble(
            {i: out.get(i, ZERO) for i in range(self.bound)}, self.blocks
        )
        assert self.table.turns == self.table.H - 1
        return self.table


def addresses(G, t):
    # t=n+4m+3 when every row has length three. A nonempty body has n>0.
    widths = range(1, (t - 4) // 4 + 1)
    count = {m: source(0, -(1 + t - 3 - 4 * m)) for m in widths}
    n = max(0, t - 7)
    live = [G.some(s for m, s in count.items() if i < t - 3 - 4 * m) for i in range(n)]
    words = []
    for j in range(len(widths)):
        col = [
            [
                G.meet(live[i], source(5 * j + 2 + k, (i + 1) * (2 * a - 1)))
                for i in range(n)
                for a in range(2)
            ]
            for k in range(3)
        ]
        # Ignore the repeated complementary default after the last row.
        active = G.some(b for m, b in count.items() if j < m)
        slots = [G.meet(active, G.some(c[i] for c in col)) for i in range(2 * n)]
        words.append((active, slots, col))
    return live, count, words


def propagate(G, n, words, sweeps):
    set_to = [ZERO] * (2 * n)
    for r in range(sweeps):
        for _, mask, _ in words[:: (-1) ** r]:
            # Repeated literals count once. Use a sign only if no other
            # sign is still possible and the clause contains this sign.
            possible = [G.meet(bit, ~set_to[i ^ 1]) for i, bit in enumerate(mask)]
            head = G.pre(possible)
            tail = G.post(possible)
            set_to = [
                G.join(x, G.meet(bit, ~G.join(head[i], tail[i + 1])))
                for i, (bit, x) in enumerate(zip(possible, set_to, strict=True))
            ]
    return set_to


def thresholds(G, n, f, words):
    # Try 1 on the free sites before the cut and 0 after it.
    ok = [ONE] * (n + 1)
    for active, _, row in words:
        first = [~active] * (n + 1)
        for col in row:

            def values(i, high, col=col):
                z = ~f[2 * i] if high else f[2 * i + 1]
                return G.join(G.meet(z, col[2 * i + 1]), G.meet(~z, col[2 * i]))

            left = G.pre([values(i, True) for i in range(n)])
            right = G.post([values(i, False) for i in range(n)])
            first = [G.some(u) for u in zip(first, left, right, strict=True)]
        ok = [G.meet(a, b) for a, b in zip(ok, first, strict=True)]
    before = G.pre(ok)
    pick = [G.meet(g, ~before[i]) for i, g in enumerate(ok)]
    above = G.post(pick)
    return [G.join(f[2 * i + 1], G.meet(~f[2 * i], above[i + 1])) for i in range(n)]


def scatter(G, t, live, count, words, x):
    out = {i: G.meet(live[i], v) for i, v in enumerate(x)}
    flags = []
    for _, _, row in words:
        bits = []
        for col in [row[0], row[2]]:
            bits.append(
                G.some(
                    G.meet(y, col[2 * i + a])
                    for i, z in enumerate(x)
                    for a, y in enumerate([~z, z])
                )
            )
        flags.append((ZERO, bits[0], ~bits[1], ONE))
    for m, b in count.items():
        first = t - 3 - 4 * m
        for j in range(m):
            for i, s in enumerate(flags[j]):
                h = first + j * (3 * m + 1) + i
                assert h < G.bound
                out[h] = G.join(out.get(h, ZERO), G.meet(b, s))
    return out


def schedule(t, sweeps=2):
    G = Gates(t)
    live, count, words = addresses(G, t)
    n = len(live)
    forced = propagate(G, n, words, sweeps)
    initial = thresholds(G, n, forced, words)
    out = scatter(G, t, live, count, words, initial)
    assert len(G.blocks) <= (20 + 4 * sweeps) * t * t
    return G.seal(out)


def direct(n, rows, passes=2):
    """Separate evaluator of the attempted SAT strategy."""
    forced = {}
    for k in range(passes):
        for row in rows[:: (-1) ** k]:
            left = {x for x in row if forced.get(abs(x), x) == x}
            if len(left) == 1:
                (x,) = left
                forced[abs(x)] = x
    for i in range(n + 1):
        x = [int(forced.get(j, j if j <= i else -j) > 0) for j in range(1, n + 1)]
        if satisfies(rows, x):
            return x
    return [int(forced.get(j, 0) > 0) for j in range(1, n + 1)]


def last_valid(plan, h, rows, n):
    """Exact verifier, small sources only. For each satisfying primary word
    all remaining conditions are binary. Check the first incompatible prefix
    by retaining the adjacent requirements on the original path order.
    """
    from implication_pair_selection import solve_binary

    t, form = pack(n, rows)
    assert plan.H == t
    ordering = plan.path
    where = {a: i for i, a in enumerate(ordering)}
    weights = [0] * len(h)
    for k, (i, j, _, _) in enumerate(h, 1):
        assert abs(where[i] - where[j]) == 1
        weights[min(where[i], where[j])] = k
    assert min(weights) > 0
    labels = terminal(plan, h)
    marked = sorted({abs(l) - 1 for row in form for l in row}, key=where.get)
    reduced = []
    for a, b in pairwise(marked):
        when = max(weights[where[a] : where[b]])
        # The path connecting consecutive marked sites requires that
        # logical one precedes only another logical one.
        reduced.append(
            (when, ((2 * labels[a] - 1) * (a + 1), (1 - 2 * labels[b]) * (b + 1)))
        )
    choices = []
    for x in product(range(2), repeat=n):
        if not satisfies(rows, x):
            continue
        pins = [(j + 1) * (2 * b - 1) for j, b in enumerate(x)]
        pairs = []
        for row in form:
            if any(l in pins for l in row):
                continue
            free = [l for l in row if -l not in pins]
            assert 1 <= len(free) <= 2
            pairs.append((free[0], free[-1]))
        choices.append((pins, pairs))

    def alive(k):
        add = [pair for when, pair in reduced if when <= k]
        for pins, pairs in choices:
            sol = solve_binary(max(marked, default=n) + 1, add + pairs, pins)
            if sol is not None:
                assert satisfies(
                    form, [int(i + 1 in sol) for i in range(max(marked) + 1)]
                )
                return True
        return False

    if not choices:
        return -1
    if alive(len(h)):
        return plan.turns
    i, j = 0, len(h)
    while j - i > 1:
        mid = (i + j) // 2
        if alive(mid):
            i = mid
        else:
            j = mid
    assert alive(i) and not alive(i + 1)
    return i


def compare(plan, n, rows, *, exact=False):
    H, C = pack(n, rows)
    assert plan.H == H
    h, cost = run(plan, C, index=True)
    assert len(plan.path) == plan.used == len(h) + 1
    y = terminal(plan, h)
    x = direct(n, rows)
    assert y[:n] == x and satisfies(C, y) == satisfies(rows, x)
    if exact:
        k = last_valid(plan, h, rows, n)
        assert (k == plan.turns) == satisfies(rows, x)
        if 0 <= k < plan.turns:
            return (cost, k + 1, h[k])
        return (cost, k, None)
    return cost, x, satisfies(rows, x)


def challenge(R=1):
    return [
        (a, b, b)
        for j in range(R)
        for a, b in [
            (3 * j + 1, 3 * j + 2),
            (-3 * j - 1, -3 * j - 2),
            (3 * j + 2, 3 * j + 3),
            (-3 * j - 2, -3 * j - 3),
        ]
    ]


def circuits():
    # The same compiled schedule for two primary inputs and an arbitrary
    # complemented AND, with its answer demanded in either direction.
    n = 3
    plan = schedule(30)
    yes = 0
    for a, b, r, s, d in product([0, 1], repeat=5):
        f, g = 2 * r - 1, 2 * (2 * s - 1)
        rows = [
            (2 * a - 1,) * 3,
            (2 * (2 * b - 1),) * 3,
            (f, -3, -3),
            (g, -3, -3),
            (-f, -g, 3),
            ((2 * d - 1) * 3,) * 3,
        ]
        c, out, ok = compare(plan, n, rows)
        assert out == [a, b, (a == r) and (b == s)]
        assert ok == (out[-1] == d)
        yes += ok
    print("complemented AND", yes, 32 - yes, c)


def census():
    from collections import Counter
    from itertools import combinations_with_replacement

    rng = Random(38)
    plan = schedule(13)
    status = Counter()
    for width, m in [(2, 2), (6, 1), (10, 0)]:
        if m == 2:
            cases = product(combinations_with_replacement([-2, -1, 1, 2], 3), repeat=2)
        elif m == 1:
            cases = [
                (tuple(rng.choice([*range(1, 7), *range(-6, 0)]) for _ in range(3)),)
                for _ in range(100)
            ]
        else:
            cases = [()]
        for rows in cases:
            cost, _, yes = compare(plan, width, rows)
            alive = any(satisfies(rows, x) for x in product(range(2), repeat=width))
            status[width, m, alive, yes] += 1
    print("one schedule", plan.turns, cost, sorted(status.items()))
    for r in [1, 2, 3]:
        n = 3 * r
        plan = schedule(19 * r + 3)
        res = compare(plan, n, challenge(r), exact=True)
        assert res[2] is not None
        print("alternating", r, res)
    for n, m in [(4, 4), (8, 3), (12, 2), (16, 1), (20, 0)]:
        A = Counter()
        plan = schedule(23)
        for _ in range(12):
            rows = [
                tuple((1 + rng.randrange(n)) * rng.choice([1, -1]) for _ in range(3))
                for _ in range(m)
            ]
            cost, _out, yes = compare(plan, n, rows)
            A[yes] += 1
        print("changed source", n, m, sorted(A.items()), sum(cost.values()))


if __name__ == "__main__":
    circuits()
    census()
