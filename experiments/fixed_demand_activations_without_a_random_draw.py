"""Keep activation and query directions visible on a deterministic public pair.

The sparse rows are yielded with the transported original checks first. A
materialization method connects them to the previous signed clause writer.
Construction in asymptotic regimes is mathematical: even the short
conditional-expectation search is far beyond practical lengths.
"""

from collections import Counter
from dataclasses import dataclass, replace
from fractions import Fraction
from itertools import product

import numpy as np
from deterministic_common_zeros_from_irreducible_quadratics import (
    CheckPrint,
    Local,
    generator,
    scaled,
)
from one_common_pair_of_checks_for_all_affine_marker_queries import Queries
from one_pair_of_signed_demand_matrices_for_every_formula_size import (
    Support,
    active,
    mux,
    pin,
)

PRIMES = 3, 5


def short_score(m, prefix):
    """Exact conditional expectation of the three kinds of bad events."""
    k = m // 100
    r = m - len(prefix)
    score = Fraction()
    for a in product(range(3), repeat=k):
        for b in product(range(5), repeat=k):
            if all(
                any(
                    sum(i * h for i, h in zip(z, col[q], strict=True)) % q
                    for q, z in ((3, a), (5, b))
                )
                for col in prefix
            ):
                p = Fraction(1, 3 if any(a) else 1) * Fraction(1, 5 if any(b) else 1)
                score += (1 - p) ** r
    for q in PRIMES:
        for t in product(range(q), repeat=k):
            if any(t) and all(
                sum(x * y for x, y in zip(t, col[q], strict=True)) % q == 0 for col in prefix
            ):
                score += Fraction(1, q**r)
        for w in product(range(q), repeat=m):
            if not 0 < sum(map(bool, w)) <= m // 262144:
                continue
            if any(w[len(prefix) :]):
                score += Fraction(1, q ** (k // 2))
            else:
                score += all(
                    sum(v * col[q][j] for v, col in zip(w, prefix)) % q == 0 for j in range(k // 2)
                )
    return score


def short_spaces(d):
    m = 2000 + 200 * d.bit_length()
    k = m // 100
    if m < 2 * 262144:
        # The prefix sees every address and therefore has no weight-one check.
        # The first 24 addresses still force a common zero.
        out = {}
        for q in PRIMES:
            axes = [(1, i) for i in range(q)] + [(0, 1)]
            first = [axes[j // 6 if q == 3 else j % 6] for j in range(24)]
            pair = np.array(first + [axes[0]] * (m - 24), dtype=np.int64).T
            out[q] = np.vstack([pair, np.eye(k - 2, m, 24, dtype=np.int64)])
        return out
    # The original search, only for the asymptotic branch. Enumerating
    # q**m elements is polynomial in d, not in m.
    cols = []
    for _ in range(m):

        def choices():
            for a in product(range(3), repeat=k):
                for b in product(range(5), repeat=k):
                    yield {3: a, 5: b}

        cols.append(min(choices(), key=lambda z: short_score(m, cols + [z])))
    assert not short_score(m, cols)
    return {q: np.array([c[q] for c in cols], dtype=np.int64).T for q in PRIMES}


class Short(CheckPrint):
    def __init__(self, q, G, d, checks, h):
        self.q = q
        self.d = d
        self.checks = checks
        self.dimension = h
        self.B = G.shape[1]
        self.lower = Local.build(q, G[:-1], 0)
        self.upper = Local.build(q, G, 0)
        self.local = [self.lower if i < h else self.upper for i in range(d)]
        self.length = d * self.B
        self.rank = self.length // 100
        assert self.rank == h + sum(len(b.columns) - 1 for b in self.local)


@dataclass
class Fixed:
    host: Support
    arms: dict

    @classmethod
    def create(cls, n, kind="short", c=1):
        p = Support.small(n)
        d = p.blank.size
        if kind == "short":
            G = short_spaces(d)
            arms = {q: Short(q, G[q], d, p.blank.left[q], n) for q in PRIMES}
        elif kind in ("power", "scaled"):
            G = generator(d, c) if kind == "power" else scaled()[0]
            arms = {q: CheckPrint(q, G, d, p.blank.left[q]) for q in PRIMES}
        else:
            raise ValueError("unknown support construction")
        return cls(p, arms)

    def rows(self, q):
        arm = self.arms[q]
        yield from arm.cross()
        for i, b in enumerate(arm.local):
            # Local with cut=0 appends one vacuous row.
            for row in b.rows(i * arm.B):
                if row:
                    yield row

    def targets(self, q, mask, i=None, b=0, fixed=()):
        arm = self.arms[q]
        v = self.host.input(mask).right(q, i, b, fixed=fixed)
        return v + (0,) * (arm.length - arm.rank - len(v))

    def dense(self):
        """Return the exact input type for the existing Printed constructor."""
        N = self.arms[3].length
        left = {
            q: tuple(tuple(row.get(j, 0) for j in range(N)) for row in self.rows(q)) for q in PRIMES
        }
        zero = {q: self.targets(q, 0) for q in PRIMES}
        return replace(self.host, blank=Queries(left, zero, self.host.blank.number, N))

    def lengths(self):
        """Actual signal lengths of the signed writer, counted by distinct rows."""
        lengths = Counter()
        for q, t in self.arms.items():

            def bill(rows, mult, q=q):
                for row in rows:
                    if row:
                        length = q + 135 * sum(min(a, q - a) for a in row.values())
                        lengths[q, length] += mult

            bill(t.cross(), 1)
            bill(t.lower.rows(0), t.dimension)
            bill(t.upper.rows(0), t.d - t.dimension)
            assert sum(v for (p, _), v in lengths.items() if p == q) == t.length - t.rank
        return lengths

    def switches(self):
        """First name and first one-based row of the variable header suffix."""
        links = sum(q * ((s - 1) // 40) * z for (q, s), z in self.lengths().items())
        # One even-length header already exists on entry to AffinePrint.
        return 133 * self.arms[3].length + 7 + links, 11 + links + (links % 2)

    def suffix(self, first, mask, i=None, fixed=(), balanced=True):
        """Names and clauses match the single and balanced settings of Printed."""
        self.host.input(mask).right(3, i, 0, fixed=fixed)
        start = first
        rows = []
        params = []

        def constant(bit):
            nonlocal start
            p = start
            start += 1
            params.append((p, bit))
            rows.extend(pin(p, bit, balanced))
            return p

        for j in range(self.host.blank.number):
            live = constant(int(i == j))
            for q in PRIMES:
                value = constant(1 - fixed[j] if j < len(fixed) else int(q == 5))
                rows.extend(mux(start, live, value))
                start += 1
        for j in range(len(self.host.clauses)):
            constant(active(mask, j))
        return tuple(params), tuple(rows)
