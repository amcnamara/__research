"""Public affine receiver. No block values or source assignment are inputs.

A returned refutation is sound on every activation. The matching rule can
decline. It is complete for the switched graph clauses in the companion test.
"""

from collections import defaultdict
from itertools import combinations, product

from one_common_pair_of_checks_for_all_affine_marker_queries import selected
from one_pair_of_signed_demand_matrices_for_every_formula_size import alphabet


def clean(row):
    if len(set(map(abs, row))) != 3:
        raise ValueError("expected three different names")
    return tuple(sorted(row, key=abs))


class Public:
    """Sparse systematic version of Support.small. Rows after the clause
    slots may differ in order. All readout indices are public.
    """

    def __init__(self, n):
        self.n = n
        self.clauses = alphabet(n)
        self.d = 14 * n + len(self.clauses)
        self.order = {c: j for j, c in enumerate(self.clauses)}
        self.left = {q: tuple(self.rows(q)) for q in (3, 5)}

    def mask(self, rows):
        return sum(1 << j for j in {self.order[clean(c)] for c in rows})

    def rows(self, q):
        n = self.n
        for i in range(n):
            yield {self.d - n + i: 1, 13 * i: q - 1}
        for j, c in enumerate(self.clauses):
            yield {13 * n + j: 1, **{13 * (abs(t) - 1): q - 1 if t > 0 else 1 for t in c}}
        for i in range(n):
            for b in range(3, 15):
                yield {13 * i + b - 2: 1, 13 * i: q - 1}

    def right(self, q, mask, query, bit, fixed=()):
        if mask < 0 or mask.bit_length() > len(self.clauses):
            raise ValueError("outside alphabet")
        pins = selected(self.n, query, bit, fixed)
        v = [(1 + pins[i] if i in pins else -4) % q for i in range(self.n)]
        for j, c in enumerate(self.clauses):
            v.append((sum(2 if t > 0 else -1 for t in c) + 10 * (1 - ((mask >> j) & 1))) % q)
        v.extend((2 - b) % q for _ in range(self.n) for b in range(3, 15))
        return tuple(v)

    def decode(self, rhs):
        """Read trial literals and active clauses from the offsets.
        Refuse malformed or noncanonical pairs.
        """
        if set(rhs) != {3, 5} or any(len(rhs[q]) != self.d - self.n for q in rhs):
            raise ValueError("shape")
        w = [(10 * a + 6 * b) % 15 for a, b in zip(rhs[3], rhs[5], strict=True)]
        pins = {}
        for i, b in enumerate(w[: self.n], 1):
            if b in (1, 2):
                pins[i] = b - 1
            elif b != 11:
                raise ValueError("pin")
        rows = []
        for j, c in enumerate(self.clauses, self.n):
            b = (w[j] - sum(2 if t > 0 else -1 for t in c)) % 15
            if b == 0:
                rows.append(c)
            elif b != 10:
                raise ValueError("activation")
        if w[self.n + len(self.clauses) :] != [(2 - b) % 15 for b in range(3, 15)] * self.n:
            raise ValueError("bad domain")
        if any(any(not 0 <= x < q for x in rhs[q]) for q in rhs):
            raise ValueError("uncanonical")
        return tuple(rows), pins

    def project(self, rhs, x):
        if len(x) != self.n:
            raise ValueError("length")
        w = {}
        for q in (3, 5):
            z = [None] * self.d
            z[: 13 * self.n : 13] = [(v - 2) % q for v in x]
            for r, b in zip(self.left[q], rhs[q], strict=True):
                i = next(iter(r))
                assert z[i] is None
                z[i] = (b - sum(a * z[j] for j, a in r.items() if j != i)) % q
                assert sum(a * z[j] for j, a in r.items()) % q == b
            w[q] = z
        return [(10 * a + 6 * b) % 15 for a, b in zip(w[3], w[5], strict=True)]

    def trial(self, mask, i, bit, fixed=()):
        return {q: self.right(q, mask, i, bit, fixed) for q in (3, 5)}


def reduce_rows(rows, pins):
    """Intersect all clauses on one triple, fix any forced literals,
    then unit propagate. None means a certified contradiction.
    """
    assigned = dict(pins)
    groups = defaultdict(set)
    for c in rows:
        groups[tuple(map(abs, c))].add(tuple(int(t < 0) for t in c))
    for scope, bad in groups.items():
        allowed = set(product((0, 1), repeat=3)) - bad
        if not allowed:
            return None
        for i, values in zip(scope, zip(*allowed, strict=True), strict=True):
            if min(values) == max(values) and assigned.setdefault(i, values[0]) != values[0]:
                return None
    while True:
        residual = set()
        before = len(assigned)
        for c in rows:
            if any(assigned.get(abs(t)) == int(t > 0) for t in c):
                continue
            d = frozenset(t for t in c if abs(t) not in assigned)
            if not d:
                return None
            if len(d) == 1:
                t = next(iter(d))
                assigned[abs(t)] = int(t > 0)
            else:
                residual.add(d)
        if len(assigned) == before:
            return residual, assigned


def capacity(residual):
    """Collect disjoint three-way requests and disjoint conflict cliques.
    The signed literals, not variable numbers, carry unit capacity.
    """
    pairs = {r for r in residual if len(r) == 2}
    edges = {frozenset(-i for i in p) for p in pairs}
    requests = set()
    for c in residual:
        if len(c) != 3:
            continue
        for p in pairs:
            for y in c:
                if -y not in p:
                    continue
                r = (c - {y}) | (p - {-y})
                if len(r) == 3 and all(frozenset(d) in edges for d in combinations(r, 2)):
                    requests.add(r)
    users = {t: i for i, r in enumerate(requests) for t in r}
    if len(users) != 3 * len(requests):
        return None
    open_slots = set(users)
    bins = []
    while open_slots:
        t = min(open_slots)
        group = {t} | {u for u in open_slots if users[u] != users[t] and frozenset((t, u)) in edges}
        if not all(frozenset(d) in edges for d in combinations(group, 2)):
            return None
        bins.append(frozenset(group))
        open_slots -= group
    return (requests, bins) if len(requests) > len(bins) else None


def decide(public, rhs):
    """Return a refutation or a genuine whole old word, else unknown."""
    data = reduce_rows(*public.decode(rhs))
    if data is None:
        return "empty", "units"
    residual, assignment = data
    if not residual:
        x = tuple(assignment.get(i, 0) for i in range(1, public.n + 1))
        if not all(public.project(rhs, x)):
            raise ArithmeticError("failed actual checks")
        return "live", x
    cert = capacity(residual)
    return ("empty", cert) if cert else ("unknown", None)


def forced(public, mask, i, fixed=()):
    trials = [decide(public, public.trial(mask, i, b, fixed)) for b in (0, 1)]
    bits = [b for b in (0, 1) if trials[b][0] == "live" and trials[1 - b][0] == "empty"]
    return (bits[0] if bits else None), trials
