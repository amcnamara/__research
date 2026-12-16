"""One response from one predetermined site of SafeFind.Raw.transmit.

Generate the commands before seeing any clauses. Run only the queried
coordinates of the enormous packets. The end offsets are justified by
SuffixOfTheSignedBank. Recompute a changing bit by projecting the current
relaxed problem and enumerating its first word, independently of the gate
calculation. A long final run of constant commands is recorded by its length.
"""

from collections import defaultdict
from dataclasses import dataclass
from functools import lru_cache
from itertools import combinations, pairwise, product
from math import isqrt

from checking_each_bit_used_to_keep_one_pair_answer import shape
from implication_pair_selection import solve_binary
from keeping_one_solution_by_deleting_a_single_pair_pattern import (
    clause,
    list_up_to,
)


def pack(n, rows):
    """Zero-based sites, DIMACS literals. Match SafeFind.Padding.pack."""
    span = 1 + sum(map(len, rows))
    t = n + len(rows) + span + 2
    result = []
    for j, row in enumerate(rows):
        loc = n + j * span + 1
        result.extend([(-loc,), (loc + len(row),)])
        result.extend((-(loc + i + 1), loc + i, x) for i, x in enumerate(row))
    return 512 * t * t, result


def satisfies(rows, x):
    return all(any(x[abs(e) - 1] == int(e > 0) for e in row) for row in rows)


class End:
    """Return the offset backwards from the very last bit, numbered zero."""

    def __init__(self, H):
        self.H = H
        self.k, self.N, self.rows = shape(H)
        m = self.rows + 2 * self.N
        self.l = isqrt(H // 512).bit_length()
        bands = 3 * self.k * m
        self.W = 108 * bands + 2 * (bands - 10 * self.N * m) + 2 * (self.l - 1)

    def tap(self, i, j, z):
        return (
            324 * self.k * (self.rows + i)
            + 108 * (self.k + 5 + 18 * j + 8)
            + 9
            + 3 * ((3 - z) % 3)
        )

    def pos(self, query):
        tag, i, j = query
        if tag == "trial":
            # Index j=-1 uses the blank second digit of target i.
            # Otherwise the probe reads whether the two first digits sum to 1.
            p = 2 * (self.H + i)
            q = p + 1 if j < 0 else 2 * (self.H + j)
            assert p < q < self.N
            return self.tap(p, q, 1)
        assert tag == "source"
        rail = 2 * (self.H + abs(j) - 1) + (self.N if j < 0 else 0)
        return 108 * (3 * self.k * i + 5 + 18 * rail + 1) + 63

    def right(self, turn, query):
        if query[0] == "across":
            assert turn == query[1]
            return query[2]
        p = self.pos(query)
        assert 0 <= p < self.W
        return 2 * (self.W + 2 * turn - p)

    def decode(self, length, offset):
        # Decode the literal layout independently, resolving only taps in use.
        assert not offset % 2
        pos = self.W + 2 * length - offset // 2
        band, sub = divmod(pos, 108)
        row, k = divmod(band, 3 * self.k)
        if row < self.H:
            col, r = divmod(k - 5, 18)
            assert sub == 63 and r == 1
            neg, key = divmod(col, self.N)
            assert neg in (0, 1) and not key % 2
            return "source", row, (1 - 2 * neg) * (1 + key // 2 - self.H)
        i = row - self.rows
        j, r = divmod(k - self.k - 5, 18)
        assert r == 8 and sub == 15 and i % 2 == 0
        return "trial", i // 2 - self.H, -1 if j == i + 1 else j // 2 - self.H


@dataclass(frozen=True)
class Choice:
    # A Boolean signal, possibly complemented. None stands for zero.
    address: tuple | None = None
    invert: int = 0

    def __invert__(self):
        return Choice(self.address, 1 - self.invert)


ZERO = Choice()
ONE = ~ZERO


@dataclass(frozen=True)
class Ban:
    left: int
    right: int
    query: tuple | None
    if_zero: tuple
    if_one: tuple


class Plan:
    """The only data for the compiler are the size and a fixed layout."""

    def __init__(self, t, start):
        self.H = 512 * t * t
        self.end = End(self.H)
        self.used = start
        self.calls = []
        self.front = self.H + 1
        self.receipts = {}
        self.path = []
        self.closing = None

    def site(self):
        self.used += 1
        assert self.used <= self.H - 2
        return self.used - 1

    def add(self, i, j, x, y):
        if i > j:
            i, j, x, y = j, i, y, x
        assert 0 <= i < j < self.used
        refs = {s.address for s in [x, y] if s.address is not None}
        assert len(refs) <= 1
        key = next(iter(refs), None)
        if key is None:
            ask = None
        elif key in self.receipts:
            # A previous pattern bit has a known coordinate from the left.
            # Endpoint order never depends on the returned value.
            ask = ("old", *self.receipts[key])
        elif key[0] == "left":
            assert key[1] == len(self.calls)
            ask = ("left", key[2])
        else:
            ask = ("end", self.end.right(len(self.calls), key))
        low = (x.invert, y.invert)
        high = tuple(s.invert ^ int(s.address is not None) for s in (x, y))
        self.calls.append(Ban(i, j, ask, low, high))
        self.front += i + j + 5
        for a, s in enumerate([x, y]):
            if s.address is not None:
                self.receipts.setdefault(s.address, (self.front - 2 + a, s.invert))

    def edge(self, u, v):
        self.add(u[0], v[0], ~u[1], v[1])

    def assemble(self, labels, spans, free=None):
        # Each marked singleton or gate chain has zero neighbours.
        # Neighbourhoods are joined in reverse dependency order.
        block = [[(i, x)] for i, x in sorted(labels.items())] + spans
        ends = [(self.site(), ZERO) for _ in range(len(block) + 1)]
        self.path = [ends[0][0]]
        for b, end in zip(block, ends[1:]):
            self.path.extend(i for i, _ in b)
            self.path.append(end[0])
        for i in [*range(len(labels)), *reversed(range(len(labels), len(block)))]:
            self.edge(ends[i], block[i][0])
            self.edge(block[i][-1], ends[i + 1])
        if free is not None:
            self.edge(ends[-1], (free, ZERO))
            self.path.append(free)
        if self.closing is not None:
            self.closing(self)
        self.first_const = self.path[-1]
        assert self.used < self.H - 1

    @property
    def turns(self):
        return len(self.calls) + self.H - self.used

    def next(self, turn):
        if turn < len(self.calls):
            return self.calls[turn]
        i = self.used + turn - len(self.calls)
        assert i < self.H
        return Ban(
            self.first_const if i == self.used else i - 1, i, None, (1, 0), (1, 0)
        )


def trial(history, i, j):
    # The two final names do not touch any of the components read here.
    V = {i} if j < 0 else {i, j}
    while True:
        n = len(V)
        for u, v, _, _ in history:
            if u in V or v in V:
                V.update([u, v])
        if len(V) == n:
            break
    order = {k: b for b, k in enumerate(sorted(V))}
    clauses = [clause(order[u], order[v], x, y) for u, v, x, y in history if u in V]
    # Include the last two coordinates as their own components, pinned to 11.
    (w,) = list_up_to(n + 2, clauses, 1, [n + 1, n + 2])
    assert w[-2:] == (1, 1)
    return w[order[i]] ^ (w[order[j]] if j >= 0 else 0)


@lru_cache(maxsize=64)
def small_trial(n, clauses):
    """Cache the first word for a *renamed* small binary problem."""
    (w,) = list_up_to(n + 2, list(clauses), 1, [n + 1, n + 2])
    assert w[-2:] == (1, 1)
    return w


def projected(adjacency, i, j):
    stack = [i] if j < 0 else [i, j]
    seen = set()
    sides = set()
    while stack:
        v = stack.pop()
        if v in seen:
            continue
        seen.add(v)
        for edge in adjacency[v]:
            sides.add(edge)
            stack.extend(edge[:2])
    order = {k: pos for pos, k in enumerate(sorted(seen))}
    constraints = tuple(
        clause(order[u], order[v], a, b) for u, v, a, b in sorted(sides)
    )
    w = small_trial(len(seen), constraints)
    return w[order[i]] ^ (w[order[j]] if j >= 0 else 0)


def run(plan, C, *, index=False, across=None, left=None):
    """Audit the positions and recompute the current responses from scratch.
    Do not retain a gate array. Prefix is the literal history, sparsely encoded.
    """
    prefix = {}
    front = 1 + plan.H
    history = []
    adjacency = defaultdict(list)
    census = {"old": 0, "trial": 0, "source": 0, "constant": plan.H - plan.used}
    for turn in range(len(plan.calls)):
        op = plan.next(turn)
        q = op.query
        if q is None:
            kind = "constant"
            b = 0
        elif q[0] == "old":
            kind = "old"
            b = prefix[q[1]] ^ q[2]
        elif q[0] == "left":
            kind = "left"
            census.setdefault(kind, 0)
            b = left(plan.end, history, q[1])
        elif across is not None and q[1] > 2 * (plan.end.W + 2 * turn):
            kind = "across"
            census.setdefault(kind, 0)
            b = across(plan.end, history, q[1])
        else:
            kind, i, j = plan.end.decode(turn, q[1])
            if kind == "source":
                row = C[i] if i < len(C) else (-1, 1)
                b = int(j in row)
            else:
                b = projected(adjacency, i, j) if index else trial(history, i, j)
        census[kind] += 1
        x, y = op.if_one if b else op.if_zero
        u, v = op.left, op.right
        assert 0 <= u < v < plan.H - 2
        front += u + v + 5
        prefix[front - 2], prefix[front - 1] = x, y
        history.append((u, v, x, y))
        if index:
            adjacency[u].append(history[-1])
            adjacency[v].append(history[-1])
    assert sum(census.values()) == plan.turns and plan.front == front
    assert plan.next(plan.turns - 1) == Ban(
        plan.H - 2, plan.H - 1, None, (1, 0), (1, 0)
    )
    return history, census


def source(r, lit):
    return Choice(("source", r, lit))


def documents(signs, dead=False):
    rows = []
    for i, (x, y) in enumerate(signs):
        a, b, c = 3 * i + 1, 3 * i + 2, 3 * i + 3
        rows.extend([((2 * x - 1) * a,), ((2 * y - 1) * b,)])
        for j, k in product(range(2), repeat=2):
            # The middle literal is the required parity site.
            rows.append(((1 - 2 * j) * a, (2 * (j ^ k) - 1) * c, (1 - 2 * k) * b))
        rows.append(((2 * (x ^ (dead and i == 0)) - 1) * a,))
    return 3 * len(signs), rows


def pieces(K, feedback, *, replace=False):
    assert 0 <= feedback < K
    n = 3 * K
    t = 25 * K + 3
    span = 15 * K + 1
    plan = Plan(t, n + 7 * K * span)
    labels = {j: ZERO for j in range(n, plan.used)}
    spans = []
    extra = []
    for i in range(K):
        a, b, z = 3 * i, 3 * i + 1, 3 * i + 2
        u = source(29 * i + 2, a + 1)
        v = source(29 * i + 5, b + 1)
        labels[a] = u
        labels[b] = v
        if i < feedback:
            picks = []
            for key in (u, v):
                left, right = plan.site(), plan.site()
                spans.append([(left, key), (right, ZERO)])
                plan.edge(*spans[-1])
                picks.append(right)
            labels[z] = u if replace else Choice(("trial", *picks))
        elif i != K - 1:
            extra.append((z, u, v))
        for j in range(7):
            loc = n + (7 * i + j) * span
            labels[loc] = ZERO
            if 2 <= j < 6:
                s, t = divmod(j - 2, 2)
                labels[loc + 1] = ~u if s else u
                labels[loc + 2] = v if t else ~v
                labels[loc + 3] = ONE
            else:
                labels[loc + 1] = ONE

    return plan, labels, spans, extra


def controls(K, feedback, *, replace=False):
    plan, labels, spans, extra = pieces(K, feedback, replace=replace)

    # A single triangle closes the common control q. When q=0, w_r=v XOR r.
    # The edge from z to w_r says that z=r implies w_r=u.
    # Therefore z=u XOR v without using a trial bit.
    def close(plan):
        q = plan.site()
        for z, u, v in extra:
            for r in range(2):
                w = plan.site()
                plan.add(w, q, v if r else ~v, ZERO)
                plan.add(z, w, ONE if r else ZERO, ~u)
        left, right = plan.site(), plan.site()
        plan.add(q, left, ONE, ZERO)
        plan.add(q, right, ONE, ONE)
        plan.add(left, right, ONE, ZERO)
        plan.add(plan.path[-1], left, ONE, ZERO)
        plan.path.extend((left, right))

    if extra:
        plan.closing = close
    plan.assemble(labels, spans, 3 * K - 1)
    return plan


def terminal(plan, h):
    """Read the oriented terminal path directly. Fix all its other sites by
    propagation. Enumerate all distinct cuts on the accessed source positions.
    The unused sites joined by the final commands create no extra projections.
    """
    path = plan.path
    choices = {(i, j): (u, v) for i, j, u, v in h}
    assert len(choices) == len(h)
    bits = {}
    for i, j in pairwise(path):
        x, y = choices.pop((min(i, j), max(i, j)))
        if i > j:
            x, y = y, x
        assert bits.setdefault(i, 1 - x) == 1 - x
        bits[j] = y
    if choices:
        # Every pair of opposite outside activations at consecutive sites
        # forces the same control value. Propagate from this consequence.
        a, b = path[-2:]
        (q,) = {i for i, j in choices if j == a and (i, b) in choices}
        assert choices[q, a] == (1, 0) and choices[q, b] == (1, 1)
        # Check the implication on the *actual* three commands.
        direction = (1 - bits[a], bits[b])
        assert direction == (1, 0)
        assert not any(
            (1, s) != choices[q, a] and (1, t) != choices[q, b] and (s, t) != direction
            for s, t in product(range(2), repeat=2)
        )
        bits[q] = 0
        while choices:
            changed = False
            for (i, j), (x, y) in list(choices.items()):
                if bits.get(i) == 1 - x or bits.get(j) == 1 - y:
                    # Path sites cannot be used as constants in the closure.
                    if i == q and j in (a, b):
                        pass
                    else:
                        assert i not in path and j not in path
                elif i in bits:
                    assert j not in path
                    assert bits.setdefault(j, 1 - y) == 1 - y
                elif j in bits:
                    assert i not in path
                    assert bits.setdefault(i, 1 - x) == 1 - x
                else:
                    continue
                changed = True
                del choices[i, j]
            assert changed
    for i in range(plan.used):
        if i not in bits:
            # Unused pack locations are also part of the path.
            raise AssertionError(i)
    return [bits[i] for i in range(plan.used)]


def finish(plan, h, C):
    x = terminal(plan, h)
    cuts = []
    assert all((x[i], x[j]) != (u, v) for i, j, u, v in h)
    # A suffix of logical ones and its constant extension through the
    # unmaterialized tail covers every terminal projection.
    relevant = {abs(lit) - 1 for row in C for lit in row}
    for i in [None, *reversed(plan.path)]:
        if i is not None:
            x[i] ^= 1
            if i not in relevant:
                continue
        if satisfies(C, x):
            cuts.append(x.copy())
    return cuts


def replay(K):
    scores = {}
    for b in sorted({0, K // 2, K - 1}):
        plan = controls(K, b)
        extra = K - b if b < K - 1 else 0
        assert plan.turns == plan.H - 1 + extra
        count = 0
        for signs in product(product(range(2), repeat=2), repeat=K):
            n, rows = documents(signs)
            H, C = pack(n, rows)
            assert H == plan.H
            h, cost = run(plan, C)
            assert cost["trial"] == b
            words = finish(plan, h, C)
            assert words and all(satisfies(rows, x) for x in words)
            assert all(
                x[:n] == [j for a, c in signs for j in (a, c, a ^ c)] for x in words
            )
            # A repeated unit in the opposite direction changes no read.
            D = pack(*documents(signs, True))[1]
            assert run(plan, D) == (h, cost)
            assert finish(plan, h, D) == []
            count += 1
        scores[b] = (count, cost, len(h), plan.turns)
    return scores


def eligibility(plan, h):
    # Every edge in a spanning forest, including its first two controls,
    # is full. Directly check all four settings again on the non-tree part.
    parent = list(range(plan.used))

    def rep(i):
        while parent[i] != i:
            parent[i] = parent[parent[i]]
            i = parent[i]
        return i

    clauses = []
    spare = []
    for i, j, u, v in h:
        a, b = rep(i), rep(j)
        if a == b:
            spare.append((i, j))
        else:
            parent[b] = a
        if spare:
            for c, d in product(range(2), repeat=2):
                assert (
                    solve_binary(
                        plan.used,
                        clauses,
                        [(2 * c - 1) * (i + 1), (2 * d - 1) * (j + 1)],
                    )
                    is not None
                )
        clauses.append(clause(i, j, u, v))
    assert len({rep(i) for i in parent}) == 1
    assert len(spare) == plan.turns - plan.H + 1


def first_loss(signs):
    # The independent verifier can condition on the unique original
    # assignment. It is never passed to the policy or used for a trial.
    n, rows = documents(signs)
    H, C = pack(n, rows)
    p = controls(len(signs), len(signs) - 1, replace=True)
    assert p.H == H
    h, c = run(p, C)
    assert c["trial"] == 0
    eligibility(p, h)
    sol = [z for a, b in signs for z in (a, b, a ^ b)]
    assert satisfies(rows, sol)
    known = [(i + 1) * (2 * b - 1) for i, b in enumerate(sol)]
    core = []
    for row in C:
        if any(l in known for l in row):
            continue
        left = [l for l in row if -l not in known]
        assert 1 <= len(left) <= 2
        core.append((left[0], left[-1]))

    def after(k):
        return solve_binary(p.used, core + [clause(*q) for q in h[:k]], known)

    assert after(0) is not None
    if after(len(h)) is not None:
        assert finish(p, h, C)
        return None
    lo, hi = 0, len(h)
    while hi - lo > 1:
        mid = (hi + lo) // 2
        if after(mid) is not None:
            lo = mid
        else:
            hi = mid
    word = after(lo)
    i, j, x, y = h[lo]
    assert after(hi) is None and ((i + 1 in word), (j + 1 in word)) == (x, y)
    # Recheck on the original, unsimplified packed clauses.
    assert satisfies(C, [int(i + 1 in word) for i in range(p.used)])
    assert not finish(p, h, C)
    return hi, h[lo]


def all_worlds(t, q, n, mask, M, inp, h):
    F = mask

    def full(i, j):
        return all(F & s & b for s in M[i] for b in M[j])

    def impose(i, j, a, b):
        nonlocal F
        assert full(i, j)
        F &= ~(M[i][a] & M[j][b])

    # Reindex the whole control block from the generated bans. In
    # particular never generate the two activations a second time.
    controls = h[-4 * t - 4 : -1]
    root = controls[0][0]
    names = {root: q, root + 2 * t + 1: q + 1, root + 2 * t + 2: q + 2}
    for k in range(t):
        names[3 * k + 2] = 3 * k
        for r in range(2):
            names[root + 2 * k + r + 1] = 3 * k + 1 + r
    assert sorted(names.values()) == list(range(n))
    for i, j, x, y in controls:
        impose(names[i], names[j], x, y)
    assert F.bit_count() == 3 and all(
        not full(i, j) for i, j in combinations(range(n), 2)
    )
    assert all(not (F & M[3 * k][1 ^ a ^ b]) for k, (a, b) in enumerate(inp))


def local_checks():
    count = 0
    # Compare the common control, all its helper bits, and the last
    # two chain positions with exhaustive worlds, up through four outputs.
    for t in range(1, 5):
        q = 3 * t
        n = q + 3
        mask = (1 << (1 << n)) - 1
        zero = [mask // ((1 << (1 << i)) + 1) for i in range(n)]
        M = [(z, mask ^ z) for z in zero]
        plan = controls(t + 1, 0)
        for inp in product(product(range(2), repeat=2), repeat=t):
            _, C = pack(*documents((*inp, (0, 0))))
            h, _ = run(plan, C)
            all_worlds(t, q, n, mask, M, inp, h)
            count += 1
    return count


def challenge():
    from collections import Counter

    score = Counter()
    for signs in product(product(range(2), repeat=2), repeat=2):
        result = first_loss(signs)
        score[result] += 1
        plan = controls(2, 1)
        _, C = pack(*documents(signs))
        h, _ = run(plan, C)
        eligibility(plan, h)
        plan = controls(2, 0)
        h, _ = run(plan, C)
        eligibility(plan, h)
    print("exhaustive", local_checks(), "replacing the trial", score)
    assert score[None] == 8


if __name__ == "__main__":
    challenge()
    for k in range(1, 5):
        print(k, replay(k))
