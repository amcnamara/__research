"""Put every signed clause and every marker choice on one pair of fixed matrices.

A solver receives a pair of ordinary affine systems or an actual signed print.
The finite constructor omits the distance amplification. The entry from_checks
accepts an annihilator of the amplified spaces in the stated block order.
"""

from copy import copy
from dataclasses import dataclass, replace
from itertools import combinations, product

from one_common_pair_of_checks_for_all_affine_marker_queries import (
    AffinePrint,
    Queries,
    affine_output,
    outer,
    selected,
)


def alphabet(n):
    if n < 3:
        raise ValueError("at least three names")
    return tuple(
        tuple(i * s for i, s in zip(indices, signs, strict=True))
        for indices in combinations(range(1, n + 1), 3)
        for signs in product((1, -1), repeat=3)
    )


def active(mask, j):
    return (mask >> j) & 1


@dataclass(frozen=True)
class Support:
    blank: Queries
    clauses: tuple

    @classmethod
    def from_checks(cls, n, checks, *, repeat=1):
        """The first d blocks are repetitions of the old affine coordinates."""
        f = alphabet(n)
        v = list(affine_output(n, f, (0,) * n))
        for j in range(len(f)):
            v[13 * n + j] += 10
        d = len(v)
        N = len(checks[3][0])
        if repeat < 1 or N < d * repeat or any(len(r) != N for q in (3, 5) for r in checks[q]):
            raise ValueError("inconsistent block dimensions")
        offset = [a for a in v for _ in range(repeat)] + [0] * (N - d * repeat)
        order = (*range(d - n, d), *range(13 * n, d - n))
        dirs = [range(i * repeat, (i + 1) * repeat) for i in order]
        obj = Queries.from_checks(checks, offset, dirs)
        return cls(replace(obj, number=n), f)

    @classmethod
    def small(cls, n):
        return cls.from_checks(n, outer(n, alphabet(n)).left)

    def input(self, mask):
        if mask < 0 or mask.bit_length() > len(self.clauses):
            raise ValueError("unexpected clause")
        constants = dict(self.blank.neutral)
        v = list(constants[3])
        for j in range(len(self.clauses)):
            v[self.blank.number + j] = (v[self.blank.number + j] - active(mask, j)) % 3
        constants[3] = tuple(v)
        return replace(self.blank, neutral=constants)

    def unamplified(self, mask, x, query, mark, *, fixed=()):
        n = self.blank.number
        v = list(affine_output(n, self.clauses, x, query, mark, fixed=fixed))
        for j in range(len(self.clauses)):
            if not active(mask, j):
                v[13 * n + j] = (v[13 * n + j] + 10) % 15
        return tuple(v)


def pin(z, b, balanced):
    """Variables 3 and 4 are forced false by the original header."""
    if not balanced:
        return [(3, 4, z if b else -z)]
    # Forbid the four odd errors in the equation x_3 XOR x_4 XOR x_z = b.
    return [
        (3 if not u else -3, 4 if not v else -4, z if b ^ u ^ v else -z)
        for u, v in product(range(2), repeat=2)
    ]


def mux(z, live, value):
    """Set z to the negative marker if live, to the selected constant otherwise."""
    return [(-live, -1, -z), (-live, 1, z), (live, -value, z), (live, value, -z)]


class Printed(AffinePrint):
    """mode=direct changes six clauses per input. Other modes change only the header."""

    def __init__(self, host, mask, query=None, *, fixed=(), mode="single", seed=812):
        if mode not in ("single", "balanced", "direct"):
            raise ValueError("unknown pin encoding")
        host.input(mask)
        n = host.blank.number
        selected(n, query, 0, fixed)
        direct = mode == "direct"
        super().__init__(host.blank, query if direct else None, seed, fixed=fixed if direct else ())
        self.pins = {}
        self.gates = {}
        self.pin_rows = {}

        def new():
            self.start += 1
            return self.start - 1

        def constant(b):
            z = new()
            self.pins[z] = b
            rows = pin(z, b, mode == "balanced")
            self.pin_rows[z] = range(len(self.header), len(self.header) + len(rows))
            self.header.extend(rows)
            return z

        switches = {}
        if not direct:
            for i in range(n):
                live = constant(int(query == i))
                for q in (3, 5):
                    value = constant(1 - fixed[i] if i < len(fixed) else int(q == 5))
                    z = new()
                    self.gates[z] = (live, value)
                    self.header.extend(mux(z, live, value))
                    switches[q, i] = z
        for j in range(len(host.clauses)):
            b = active(mask, j)
            switches[3, n + j] = (-self.last if b else self.last) if direct else constant(b)
        row = {3: 0, 5: 0}
        first = True
        for q, seq, link in self.packets:
            key = (q, row[q])
            if first and key in switches:
                assert seq[0] == (self.last if q == 3 else -self.last)
                seq[0] = switches[key]
            first = not link
            if first:
                row[q] += 1
        assert row == {q: len(host.blank.left[q]) for q in (3, 5)}
        if len(self.header) % 2:
            self.header.append(self.header[0])

    def substitute(self, mark):
        """Evaluate the forced controls before applying the original packet reader."""
        values = dict(self.pins)
        for z, (live, value) in self.gates.items():
            values[z] = 1 - mark if values[live] else values[value]
        raw = copy(self)
        raw.packets = []
        for q, seq, link in self.packets:
            if seq[0] in values:
                seq = [-self.last if values[seq[0]] else self.last] + seq[1:]
            raw.packets.append((q, seq, link))
        return raw, values

    def controls(self, mark, x, dummy=0, field_only=None):
        raw, values = self.substitute(mark)
        result = AffinePrint.controls(raw, mark, x, dummy, field_only)
        result.update(values)
        return result

    def numbered(self, trial, stats):
        raw, _ = self.substitute(trial)
        return AffinePrint.numbered(raw, trial, stats)
