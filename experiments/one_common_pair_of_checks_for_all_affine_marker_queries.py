"""Keep both demand check matrices fixed when asking for another input bit.

The unamplified finite controls use the outer affine coordinates only.
A general query can also be given any amplified matrix and its repeated
spare supports, as long as the latter remain independent modulo the kernel.
"""

from dataclasses import dataclass

from dense_checks_on_numbered_demand_intervals import Dense
from joint_cover_on_reindexed_demand_checks import basis
from linear_support_by_two_recovered_evaluation_spaces import dot


def selected(n, query, beta, fixed):
    if (
        len(fixed) > n
        or any(b not in (0, 1) for b in fixed)
        or beta not in (0, 1)
        or query is not None
        and query not in range(len(fixed), n)
    ):
        raise ValueError("overlapping or invalid query")
    values = dict(enumerate(fixed))
    if query is not None:
        values[query] = beta
    return values


def affine_output(n, clauses, x, query=None, beta=0, *, fixed=()):
    """Canonical values in Z/15. Query indices are zero based."""
    if len(x) != n:
        raise ValueError("inconsistent marked input")
    active = selected(n, query, beta, fixed)
    values = [a - b for a in x for b in range(2, 15)]
    for clause in clauses:
        if not 1 <= len(clause) <= 3 or any(not 1 <= abs(v) <= n for v in clause):
            raise ValueError("expected clauses on at most three variables")
        values.append(sum(x[v - 1] if v > 0 else 1 - x[-v - 1] for v in clause))
    values.extend(a + (active[j] - 1 if j in active else -6) for j, a in enumerate(x))
    return tuple(a % 15 for a in values)


def dualize(q, rows, spares):
    """Row-reduce the check evaluations on the public spare directions."""
    rows = [list(r) for r in rows]
    for i, s in enumerate(spares):

        def at(r, sites=s):
            return sum(r[j] for j in sites) % q

        p = next((k for k in range(i, len(rows)) if at(rows[k])), None)
        if p is None:
            raise ValueError("dependent spare coordinates modulo the kernel")
        rows[i], rows[p] = rows[p], rows[i]
        inv = pow(at(rows[i]), -1, q)
        rows[i] = [a * inv % q for a in rows[i]]
        for k, r in enumerate(rows):
            v = at(r)
            if k != i and v:
                rows[k] = [(a - v * b) % q for a, b in zip(r, rows[i], strict=True)]
    return tuple(map(tuple, rows))


@dataclass(frozen=True)
class Queries:
    left: dict
    neutral: dict
    number: int
    size: int

    @classmethod
    def from_checks(cls, checks, offset, spares):
        left = {q: dualize(q, checks[q], spares) for q in (3, 5)}
        rhs = {q: tuple(dot(row, offset) % q for row in left[q]) for q in left}
        return cls(left, rhs, len(spares), len(offset))

    def right(self, q, i, beta, *, fixed=()):
        active = selected(self.number, i, beta, fixed)
        return tuple(
            (y + (5 + active[j] if j in active else 0)) % q for j, y in enumerate(self.neutral[q])
        )

    def valid(self, w, i, beta, q, *, fixed=()):
        return all(
            (dot(row, w) - y) % q == 0
            for row, y in zip(self.left[q], self.right(q, i, beta, fixed=fixed), strict=True)
        )


def outer(n, clauses):
    """No large extension-field objects in the literal test."""
    zero = affine_output(n, clauses, (0,) * n)
    generators = []
    for i in range(n):
        x = [int(i == j) for j in range(n)]
        generators.append([a - b for a, b in zip(affine_output(n, clauses, x), zero, strict=True)])
    d = len(zero)
    checks = {q: basis(q, generators, d) for q in (3, 5)}
    return Queries.from_checks(checks, zero, [(j,) for j in range(d - n, d)])


class AffinePrint(Dense):
    """The last header control is fixed false, independently of the query."""

    def __init__(self, system, query, seed=812, *, fixed=()):
        selected(system.number, query, 0, fixed)
        super().__init__({3: [(0,) * system.size], 5: [(0,) * system.size]}, 0, seed)
        assert not self.packets and self.start == self.last + 1
        blocks = [[self.mask[j] for j in group] + [-self.last, self.last] for group in self.pools]
        for q in (3, 5):
            for a, (row, rhs) in enumerate(zip(system.left[q], system.neutral[q], strict=True)):
                # Reserve one shift at the very start of the first packet.
                # Inactive value is zero at 3, one at 5. A query substitutes
                # the same negative marker in its place at both primes.
                old = int(q == 5)
                bit = 1 - fixed[a] if a < len(fixed) else old
                signals = [-1 if a == query else (-self.last if bit else self.last)]
                signals.extend([-self.last] * ((-rhs - old) % q))
                signals.extend([self.last] * (q - len(signals)))
                for block, c in zip(blocks, row, strict=True):
                    v = (c + q // 2) % q - q // 2
                    if v:
                        signals.extend((block if v > 0 else [-x for x in block]) * abs(v))
                self.add(q, signals)
        self.header.extend((-3, 4, -j) for j in range(self.last + 1, self.start))
        if len(self.header) % 2:
            self.header.append(self.header[0])
