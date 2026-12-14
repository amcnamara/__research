"""Access one signed 3-clause without lengths derived from private row entries.

Expanded is the full small-example emitter. Numbered gets only dimensions,
public offsets, and header data. Its coefficient callback is invoked at
most once per request, even for a signed output including all three names.
All addresses other than named SAT variables start at zero.
"""

from dataclasses import dataclass
from functools import lru_cache
from itertools import combinations

from crossed_charge_graphs_with_separate_token_pools import module
from dense_checks_on_numbered_demand_intervals import Dense
from one_common_pair_of_checks_for_all_affine_marker_queries import selected
from one_pair_of_signed_demand_matrices_for_every_formula_size import (
    Printed,
    active,
    mux,
    pin,
)


def positives(q, c, copies):
    return ((int(c) + copies) * pow(2, -1, q)) % q


class Expanded(Printed):
    """Keep the old selector header, packet builder, truth lift and two banks."""

    def __init__(self, host, mask, query=None, *, fixed=(), mode="single", seed=812, short=True):
        if mode not in ("single", "balanced"):
            raise ValueError("a header selector is required")
        self.short = int(bool(short))
        self.records = {q: iter(host.blank.left[q]) for q in (3, 5)}
        super().__init__(host, mask, query, fixed=fixed, mode=mode, seed=seed)

    def add(self, q, seq):
        if not seq:  # empty preliminary matrices used by Dense
            return
        row = next(self.records[q])
        signals = seq[:q]
        length = q - self.short
        for c, group in zip(row, self.pools, strict=True):
            positive = positives(q, c, length)
            bundle = [self.mask[i] for i in group] + [-self.last, self.last]
            for j in range(length):
                signals.extend(bundle if j < positive else [-v for v in bundle])
        super().add(q, signals)


@dataclass
class Template:
    raw: list
    local: dict
    slots: dict
    hit: tuple


@lru_cache(maxsize=12)
def template(q, count):
    p, raw, priv = module(q, count)
    slots = {v: i for i, v in enumerate(p.source)}
    local = {v: i for i, v in enumerate(priv)}
    assert len(slots) == count and not ({3} & slots.keys())
    hits = [[] for _ in slots]
    for i, row in enumerate(raw):
        assert len(row) == len(set(map(abs, row))) == 3
        assert sum(abs(x) in slots for x in row) <= 1
        for j, x in enumerate(row):
            if abs(x) in slots:
                hits[slots[abs(x)]].append((i, j, 1 if x > 0 else -1))
    assert all(len(h) == 2 * q for h in hits)
    return Template(raw, local, slots, tuple(h[0] for h in hits))


class Shape:
    def __init__(self, q, size, short):
        self.q = q
        self.copies = q - short
        length = q + 135 * size * self.copies
        self.packets = (length + 39) // 40
        self.links = q * (self.packets - 1)
        self.first = template(q, 40 + q)
        self.middle = template(q, 40 + 2 * q)
        self.last = template(q, 1 + (length - 1) % 40 + q)
        self.clauses = self.total(lambda t: len(t.raw))
        self.private = self.total(lambda t: len(t.local))

    def total(self, count):
        return count(self.first) + (self.packets - 2) * count(self.middle) + count(self.last)

    def packet(self, r):
        """Template, preceding clauses, preceding private names."""
        if r == 0:
            return self.first, 0, 0
        return (
            self.last if r == self.packets - 1 else self.middle,
            len(self.first.raw) + (r - 1) * len(self.middle.raw),
            len(self.first.local) + (r - 1) * len(self.middle.local),
        )

    def locate(self, k):
        if k < len(self.first.raw):
            return 0
        if k >= self.clauses - len(self.last.raw):
            return self.packets - 1
        return 1 + (k - len(self.first.raw)) // len(self.middle.raw)


_PAIRS = tuple(combinations(range(60), 2))
_TOKEN = 4 * 131 + 2 + 133
_BANK = 60 * _TOKEN + len(_PAIRS) * 133


class Numbered:
    def __init__(
        self,
        size,
        n,
        clauses,
        neutral,
        mask,
        query=None,
        *,
        fixed=(),
        mode="single",
        seed=812,
        short=True,
    ):
        """size groups, n marker choices and clauses activation bits.

        neutral[q] is the public RHS before activation. The n + clauses
        switched rows at three, and n at five, must come first as in Printed.
        """
        selected(n, query, 0, fixed)
        if (
            mode not in ("single", "balanced")
            or size <= 0
            or clauses < 0
            or mask < 0
            or mask.bit_length() > clauses
            or len(neutral[3]) < n + clauses
            or len(neutral[5]) < n
        ):
            raise ValueError("invalid dimensions, header mode or clause mask")
        self.size = size
        self.neutral = neutral
        self.shape = {q: Shape(q, size, int(bool(short))) for q in (3, 5)}
        self.public = Dense({q: [(0,) * size] for q in (3, 5)}, 0, seed)
        self.last = self.public.last
        self.link = {}
        cursor = self.last + 1
        for q, g in self.shape.items():
            self.link[q] = cursor
            cursor += len(neutral[q]) * g.links
        self.links = cursor - self.last - 1
        self.pad_end = len(self.public.header) + self.links + (self.links % 2)
        self.tail = []
        self.switch = {}

        def constant(b):
            nonlocal cursor
            z = cursor
            cursor += 1
            self.tail.extend(pin(z, b, mode == "balanced"))
            return z

        for i in range(n):
            live = constant(int(query == i))
            for q in (3, 5):
                c = constant(1 - fixed[i] if i < len(fixed) else int(q == 5))
                self.switch[q, i] = cursor
                self.tail.extend(mux(cursor, live, c))
                cursor += 1
        for j in range(clauses):
            self.switch[3, n + j] = constant(active(mask, j))
        if len(self.tail) % 2:
            self.tail.append(self.public.header[0])
        self.rows = {}
        self.start = {}
        count = self.pad_end + len(self.tail)
        for q, g in self.shape.items():
            self.rows[q] = count
            self.start[q] = cursor
            count += len(neutral[q]) * g.clauses
            cursor += len(neutral[q]) * g.private
        self.banks = count
        self.bank_start = cursor
        self.count = count + 2 * _BANK * size
        self.names = cursor - 1 + 120 * 264 * size

    def bank(self, k):
        b, k = divmod(k, _BANK)
        i, side = divmod(b, 2)
        start = self.bank_start + b * 60 * 264
        if k >= 60 * _TOKEN:
            pair, j = divmod(k - 60 * _TOKEN, 133)
            left, right = _PAIRS[pair]
            return -start - 264 * left - j, -start - 264 * right - j, 3
        token, r = divmod(k, _TOKEN)
        a = start + 264 * token
        if r < 524:
            j, t = divmod(r, 4)
            x = a if j == 0 else a + 132 + j
            y, z = a + j + 1, a + 133 + j
            return ((x, y, -z), (-x, z, 3), (-y, z, 3), (-x, -y, 3))[t]
        if r < 526:
            return ((a + 263, a + 132, 3), (-a - 263, -a - 132, 3))[r - 524]
        j = r - 526
        c = self.public.mask[self.public.pools[i][j]]
        return -a - j, c if self.public.swaps[i] ^ side else -c, 3

    def source(self, read, q, i, r, t):
        g = self.shape[q]
        start = self.link[q] + i * g.links
        if r:
            if t < q:
                return -start - (r - 1) * q - t
            t -= q
        if t >= 40:
            return start + r * q + t - 40
        j = 40 * r + t
        old = int(q == 5)
        if j == 0:
            return self.switch.get((q, i), -self.last if old else self.last)
        if j < q:
            return -self.last if j <= (-int(self.neutral[q][i]) - old) % q else self.last
        col, within = divmod(j - q, 135 * g.copies)
        rep, b = divmod(within, 135)
        v = (
            self.public.mask[self.public.pools[col][b]]
            if b < 133
            else (-self.last if b == 133 else self.last)
        )
        return v if rep < positives(q, read(q, i, col), g.copies) else -v

    def clause(self, k, read):
        if k < 0 or k >= self.count:
            raise IndexError(k)
        head = self.public.header
        if k < len(head):
            return head[k]
        if k < self.pad_end:
            j = k - len(head)
            return (-3, 4, -self.last - 1 - j) if j < self.links else head[0]
        if k < self.rows[3]:
            return self.tail[k - self.pad_end]
        if k >= self.banks:
            return self.bank(k - self.banks)
        q = 3 if k < self.rows[5] else 5
        g = self.shape[q]
        i, idx = divmod(k - self.rows[q], g.clauses)
        r = g.locate(idx)
        p, skip, fresh = g.packet(r)
        start = self.start[q] + i * g.private + fresh
        out = []
        for v in p.raw[idx - skip]:
            a = abs(v)
            if a in p.slots:
                w = self.source(read, q, i, r, p.slots[a])
            elif a == 3:
                w = 3
            else:
                w = start + p.local[a]
            out.append(w if v > 0 else -w)
        return tuple(out)

    def probe(self, q, i, col, rep):
        """Index of an occurrence of the last, positive constant in a copy."""
        g = self.shape[q]
        if (
            col not in range(self.size)
            or i not in range(len(self.neutral[q]))
            or rep not in range(g.copies)
        ):
            raise IndexError((q, i, col, rep))
        r, t = divmod(q + (col * g.copies + rep) * 135 + 134, 40)
        p, skip, _ = g.packet(r)
        j, x, sign = p.hit[t + (q if r else 0)]
        return self.rows[q] + i * g.clauses + skip + j, x, sign

    def coefficient(self, q, i, col, oracle):
        g = self.shape[q]
        plus = 0
        for rep in range(q - 1):  # at most q-1 positive copies, even at full length
            k, x, sign = self.probe(q, i, col, rep)
            v = oracle(k)[x] * sign
            if abs(v) != self.last:
                raise ValueError("inconsistent constant position")
            plus += int(v > 0)
        return (2 * plus - g.copies) % q
