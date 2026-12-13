"""Public signed demand formulas with exclusions across arbitrary opposite lists.

All bounds are computed on every site before trying the raw marker.
The first permutation is chosen by exact conditional second moments.
"""

from collections import Counter, defaultdict
from math import isqrt

from public_addresses_from_disconnected_demands_with_paired_exclusions import (
    PairedPublic,
    Selector,
    check,
    insert,
)


def bound(k, dom, edges):
    """Return Hall slack and four bounds uniform over both site signs."""
    A = Counter((i, x, y) for i, x, j, y in edges)
    mass = Counter()
    core = Counter()
    off = defaultdict(list)
    for i, x, j, y in edges:
        mass[y] += 1
        if dom[i] == dom[j]:
            core[j, x] += 1
        else:
            off[j].append((i, x, y))
    rc = Counter()
    for (j, x), c in core.items():
        rc[j] = max(c, rc[j])
    for j, attacks in off.items():
        # Pay for the most frequent site first. Each other
        # sender slot x can be spent on only one row i.
        heavy = max(Counter(y for i, x, y in attacks).items(), key=lambda pair: (pair[1], pair[0]))[
            0
        ]
        per_row = Counter((i, x) for i, x, y in attacks if y != heavy)
        by_slot = Counter()
        for (i, x), w in per_row.items():
            by_slot[x] = max(by_slot[x], w)
        rc[j] += min(len({y for _, _, y in attacks}), 1 + sum(by_slot.values()))
    B = max(rc.values(), default=0)
    D = max(mass.values(), default=0) // k
    M = max(A.values(), default=0)
    S = sum(w * w for w in A.values())
    s = 1 + isqrt(max(0, S - 1) // (k - 1))
    return k - B - 3 - D - s - 2 * M, B, D, s, M


def cost(data, first, remaining, loads, scale, dom):
    """k^2 times the conditional expected potential, as numerator/denominator."""
    k, cols, totals = data
    r = len(remaining)
    denom = r * (r - 1) if r > 1 else 1
    unit = r - 1 if r > 1 else 1
    known = Counter()
    holes = unseen = 0
    for i, x in first.items():
        holes += x not in dom[i]
        for y, d in loads.get((i, x), ()):
            known[y] += d

    total = Counter()
    rows, columns = Counter(), Counter()
    square = 0
    for i in cols[len(first) :]:
        for x in remaining:
            unseen += x not in dom[i]
            for y, d in loads.get((i, x), ()):
                total[y] += d
                rows[i, y] += d
                columns[x, y] += d
                square += d * d

    answer = k * k * scale * (denom * holes + unit * unseen)
    # terms with zero, one and two distinct unseen hits
    for y, S in totals.items():
        shift = k * known[y] - S
        answer += denom * shift * shift + 2 * unit * k * shift * total[y]
    answer += k * k * unit * square
    if r > 1:
        answer += (
            k
            * k
            * (
                sum(x * x for x in total.values())
                + square
                - sum(x * x for x in rows.values())
                - sum(x * x for x in columns.values())
            )
        )
    return answer, denom


def repair(first, senders, dom):
    """Resolve each hole with one slot swap, leaving all slot sets fixed."""
    holes = sum(x not in dom[i] for i, x in first.items())
    for i in senders:
        if first[i] not in dom[i]:
            j = next(j for j in senders if first[j] in dom[i] and first[i] in dom[j])
            first[i], first[j] = first[j], first[i]
    check(all(first[i] in dom[i] for i in senders))
    return holes


def balanced(k, senders, X, receivers, Y, edges, dom, guarantee):
    """Use any chosen k sites per side. No random choices or trial failures."""
    slack, B, D, s, M = guarantee
    check(slack >= 0 and len(senders) == len(receivers) == len(X) == len(Y) == k)
    loads = defaultdict(Counter)
    totals = Counter()
    edges = [(i, x, j, y) for i, x, j, y in edges if x in X and y in Y]
    for i, x, j, y in edges:
        loads[i, x][y] += 1
        totals[y] += 1
    loads = {key: tuple(table.items()) for key, table in loads.items()}
    data = k, senders, totals
    remaining = set(X)
    first = {}
    scale = 4 * M * s
    prev, den = cost(data, first, remaining, loads, scale, dom)
    check(prev <= den * k * k * (s * s + scale))
    for i in senders:
        choices = []
        for x in remaining:
            num, d = cost(data, first | {i: x}, remaining - {x}, loads, scale, dom)
            choices.append((num, x))
        check(sum(v for v, _ in choices) * den == prev * d * len(remaining))
        (prev, x), den = min(choices), d
        first[i] = x
        remaining.remove(x)

    holes = repair(first, senders, dom)
    allowed = {j: dom[j] & Y for j in receivers}
    loss = Counter()
    for i, x, j, y in edges:
        if first[i] == x:
            allowed[j].discard(y)
            loss[y] += 1
    low = min(map(len, allowed.values()))
    high = max(sum(y not in allowed[j] for j in receivers) for y in Y)
    check(max(loss.values(), default=0) <= D + s + 2 * M)
    check(low >= k - B - 2 >= high)
    dest = first | insert(receivers, allowed, sorted(Y))
    check(not any(dest[i] == x and dest[j] == y for i, x, j, y in edges))
    return dest, (holes, low, high)


class EveryOpposite(PairedPublic):
    """All remote conflicts must join opposite sides. No pairing required."""

    def _read_conflicts(self, contacts):
        edges = sorted({(t, i, u, j) if self.side[t] else (u, j, t, i) for t, i, u, j in contacts})
        reverse = [(j, y, i, x) for i, x, j, y in edges]
        self.trials = [bound(self.k, self.dom, rows) for rows in (reverse, edges)]
        self.order = max((0, 1), key=lambda t: self.trials[t][0])
        check(self.trials[self.order][0] >= 0)
        self.edges = (reverse, edges)[self.order]

    def place(self, a, *, ignore_pairs=False):
        if ignore_pairs:
            return super().place(a, ignore_pairs=True)
        rows = [
            sorted(t for t in self.dom if self.side[t] == s) for s in (self.order, 1 - self.order)
        ]
        sites = [
            set([i for i in self.sites if int(a[i] == self.pos[i]) == s][: self.k])
            for s in (self.order, 1 - self.order)
        ]
        dest, self.trace = balanced(
            self.k,
            rows[0],
            sites[0],
            rows[1],
            sites[1],
            self.edges,
            self.dom,
            self.trials[self.order],
        )
        return dest


def public(clauses, index=0):
    try:
        return EveryOpposite(clauses).unrank(index)
    except (AssertionError, ValueError, KeyError, StopIteration, IndexError, TypeError):
        return None


def addresses(clauses, index=0):
    rows = tuple(map(tuple, clauses))
    word = public(rows, index)
    return None if word is None else tuple(Selector(word, rows, s) for s in (0, 1))
