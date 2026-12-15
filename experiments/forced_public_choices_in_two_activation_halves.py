"""Public forced bit from a pair of independent activation arrays.

The ordered public left matrices, query position and preceding bits are
public. The sets themselves are never inputs to the receiver. The fixed
part of a mask is checked when receiving an unpromised pair of trials.
"""

from itertools import product

from visible_clauses_on_two_fixed_demand_matrices import Public, clean


def ternary(row, n):
    """All signs of distinct spare names. No auxiliary choices."""
    need = 3 - len(row)
    # At most len(row) of the first three names can be occupied.
    # These give exactly the same first spare names as scanning all n.
    pad = [i for i in range(1, min(n, 3) + 1) if i not in map(abs, row)][:need]
    assert len(pad) == need
    for signs in product((1, -1), repeat=need):
        yield clean(tuple(row) + tuple(t * b for t, b in zip(pad, signs, strict=True)))


class Layout:
    def __init__(self, n, query):
        self.n = n
        self.query = query
        k = (n - query + 5) // 10
        if k < 2 or query < 0:
            raise ValueError("short public list")
        self.k = k
        self.m = k**3
        mark = query + 1
        cursor = iter(range(mark + 1, n + 1))

        def allocate(t):
            return tuple(next(cursor) for _ in range(t))

        self.groups = (allocate(2 * k), allocate(k), allocate(k))
        self.copy = allocate(2 * k)
        self.chains = []
        rows = set()

        def require(*lits):
            rows.update(ternary(lits, n))

        for flags in self.groups:
            prefix = flags[0]
            chain = allocate(len(flags) - 2)
            self.chains.append(chain)
            for x, y in zip(flags[1:-1], chain, strict=True):
                # Prefix and next flag disjoint, new prefix their union.
                require(-prefix, -x)
                require(-prefix, y)
                require(-x, y)
                require(prefix, x, -y)
                prefix = y
            require(-prefix, -flags[-1])
            require(prefix, flags[-1])
        for j, (x, u) in enumerate(zip(self.groups[0], self.copy, strict=True)):
            require(-x, u)
            require(x, -u)
            require(-x, mark if j >= k else -mark)
        self.tail = tuple(cursor)
        assert len(self.tail) < 10
        for i in self.tail:
            require(-i)
        self.base = frozenset(rows)

    def banks(self):
        """Alice and Bob each have an array of m slots at each output bit."""
        for side, first in enumerate((self.groups[0], self.copy)):
            for b in (0, 1):
                for j, cells in enumerate(product(first[b*self.k:(b+1)*self.k], *self.groups[1:])):
                    c = clean(tuple(-v for v in cells))
                    assert c not in self.base
                    yield side, b, j, c

    def assemble(self, p, sets):
        """Producer only. At each private slot the permission is membership."""
        if len(sets) != 2 or any(len(s) != 2 or any(not 0 <= u < 1 << self.m for u in s) for s in sets):
            raise ValueError("four sets required")
        return p.mask(self.base | {
            c for side, b, j, c in self.banks() if not sets[side][b] >> j & 1
        })

    def word(self, history, b, j):
        """All prefixes, copies and unused positions are determined."""
        if len(history) != self.query or b not in (0, 1) or j not in range(self.m):
            raise ValueError("bad address")
        a, w = divmod(j, self.k**2)
        y, z = divmod(w, self.k)
        x = list(history) + [b] + [0] * (self.n - self.query - 1)
        for flags, chain, at in zip(self.groups, self.chains, (b * self.k + a, y, z), strict=True):
            x[flags[at] - 1] = 1
            for i, v in enumerate(chain, 1):
                x[v - 1] = int(at <= i)
        x[self.copy[b * self.k + a] - 1] = 1
        return tuple(x)


def matching_masks(layout, rows):
    active = set(rows)
    if not layout.base <= active:
        raise ValueError("not the required core")
    active -= layout.base
    out = [[0, 0], [0, 0]]
    for i, b, j, c in layout.banks():
        if c in active:
            active.remove(c)
        else:
            out[i][b] |= 1 << j
    if active:
        raise ValueError("extra active clause")
    return tuple(map(tuple, out))


def receive(p, history, trials):
    """Strict receiver on the ordered public pair. All bits before the
    queried name are fixed. Free names after the selectors are forced low.
    Returns one verified word per live bit. A malformed layout raises ValueError.
    """
    if len(trials) != 2 or any(t not in (0, 1) for t in history):
        raise ValueError("two trials with one binary history")
    l = Layout(p.n, len(history))
    if p.left != {q: tuple(p.rows(q)) for q in (3, 5)}:
        raise ValueError("noncanonical public left pair")
    views = []
    for b in (0, 1):
        rows, pins = p.decode(trials[b])
        if pins != dict(enumerate(tuple(history) + (b,), 1)):
            raise ValueError("wrong pins")
        views.append(rows)
    if views[0] != views[1]:
        raise ValueError("two different bodies")
    left, right = matching_masks(l, views[0])
    answers = {}
    for b in (0, 1):
        hits = left[b] & right[b]
        if hits:
            j = (hits & -hits).bit_length() - 1
            x = l.word(history, b, j)
            if not all(p.project(trials[b], x)):
                raise ValueError("failed original projection")
            answers[b] = x
    return answers


def quadratic_probe(p, layout, b, subset, activation):
    """Grant ONE XOR of the selected pairwise permission products.

    This implements the stronger read by ordinary operations for testing.
    Its physical cost still includes actually inspecting the named slots.
    """
    if b not in (0, 1) or subset < 0 or subset.bit_length() > layout.m:
        raise ValueError("unknown probe")
    pairs = {}
    answer = 0
    for side, t, j, c in layout.banks():
        if t == b and (subset >> j) & 1:
            permitted = 1 ^ ((activation >> p.order[c]) & 1)
            if side == 0:
                pairs[j] = permitted
            else:
                answer ^= pairs[j] & permitted
    return answer


def one_probe(p, layout, activation, coin, subset):
    """Requires promised layout, independent fair coin and uniform subset."""
    hit = quadratic_probe(p, layout, coin, subset, activation)
    return coin if hit else 1 - coin
