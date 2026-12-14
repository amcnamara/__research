"""Why independent integer marginals are insufficient on a public XOR switch.

Around a point falsifying one unpinned parity check, exhibit signed integer
laws at level three on all public old labels. They have no common real
support. The construction includes the rank drop specific to characteristic 3.
"""

from collections import Counter, defaultdict
from itertools import combinations, product


def nonzero(c):
    return {k: w for k, w in c.items() if w}


def restrict(table, positions):
    ans = Counter()
    for atom, w in table.items():
        ans[tuple(atom[i] for i in positions)] += w
    return nonzero(ans)


def direction(row):
    order = tuple(sorted(row, key=abs))
    scale = 1 if order[0] > 0 else -1
    return tuple(t * scale for t in order), scale


def binary_read(public, rhs):
    """Specialized acquisition control from public offsets, not a generic
    affine relaxation solver. Accept a union of complete Boolean XOR packets.
    """
    rows, pins = public.decode(rhs)
    packet = defaultdict(set)
    for row in rows:
        packet[tuple(map(abs, row))].add(tuple(int(i < 0) for i in row))
    equations = []
    for names, forbidden in packet.items():
        parity = {sum(a) % 2 for a in forbidden}
        if len(forbidden) != 4 or len(parity) != 1:
            raise ValueError("not a ternary parity packet")
        equations.append((sum(1 << (i - 1) for i in names), 1 - next(iter(parity))))
    equations.extend((1 << (i - 1), v) for i, v in pins.items())
    piv = {}
    for row, v in equations:
        while row:
            i = row.bit_length() - 1
            if i not in piv:
                break
            p, b = piv[i]
            row ^= p
            v ^= b
        if not row:
            if v:
                return None
        else:
            piv[i] = (row, v)
    w = 0
    for i in sorted(piv):
        a, b = piv[i]
        w |= (b ^ ((w & a).bit_count() & 1)) << i
    x = tuple((w >> i) & 1 for i in range(public.n))
    if not all(public.project(rhs, x)):
        raise ArithmeticError("recovered binary word violates a public row")
    return x


class Separate:
    def __init__(self, public, rhs, x):
        self.p = public
        values = public.project(rhs, x)
        missing = [j for j, v in enumerate(values) if not v]
        if len(missing) != 1:
            raise ValueError("one missed entry required")

        def centered(row):
            return direction(tuple(-t if x[abs(t) - 1] else t for t in row))

        self.names = [centered((i,)) for i in range(1, public.n + 1) for _ in range(13)]
        self.names.extend(centered(row) for row in public.clauses)
        self.names.extend(centered((i,)) for i in range(1, public.n + 1))
        self.offsets = values
        self.live = defaultdict(lambda: set(range(15)))
        for (u, s), v in zip(self.names, values, strict=True):
            self.live[u].discard((-v * s) % 15)
        a, sign = self.names[missing[0]]
        if len(a) != 3 or min(a) < 0 or sign != 1 or not {2, 3, 5} <= self.live[a]:
            raise ValueError("not the normalized parity defect")
        self.a = a
        self.local = {}
        self.pairs = {}
        self.singles = {u: {(0,): 1} for u in self.live}
        self.singles[a] = {(2,): 1, (3,): 1, (5,): -1}
        for i in a:
            b, s = direction(tuple(j if j == i else -j for j in a))
            word = (a, b, (i,))
            table = {(3, 12 * s % 15, 0): 1, (2, 0, 1): 1, (5, 12 * s % 15, 1): -1}
            self.local[frozenset(word)] = (word, table)
            for r, j in combinations(range(3), 2):
                self.keep(word[r], word[j], restrict(table, (r, j)))
        self.outside = {}
        for u in self.live:
            if len(u) != 3:
                continue
            paired = [v for v in u if abs(v) in a]
            if len(paired) != 2 or min(paired) * max(paired) > 0:
                continue
            y = sum(2 if t == a[0] else -2 if t == -a[0] else 0 for t in u) % 3
            t = next(b for b in range(y, 15, 3) if b in self.live[u])
            self.outside[u] = t
            self.keep(a, u, {(2, t): 1, (3, 0): 1, (5, t): -1})
        for u, v in self.pairs:
            w = self.pairs[u, v]
            assert restrict(w, (0,)) == self.singles[u]
            assert restrict(w, (1,)) == self.singles[v]
        for u, m in self.singles.items():
            assert all(t in self.live[u] for (t,) in m)

    def keep(self, u, v, w):
        for a, b, indices in [(u, v, (0, 1)), (v, u, (1, 0))]:
            t = restrict(w, indices)
            if self.pairs.setdefault((a, b), t) != t:
                raise ValueError("inconsistent shared edge")

    def pair(self, x, y):
        if (x, y) in self.pairs:
            return self.pairs[x, y]
        return {
            (a, b): w * t
            for ((a,), w), ((b,), t) in product(self.singles[x].items(), self.singles[y].items())
        }

    def law(self, scope):
        if len(scope) != len(set(scope)):
            raise ValueError("apply the aliases outside this call")
        if len(scope) == 1:
            return self.singles[scope[0]]
        if len(scope) == 2:
            return self.pair(*scope)
        if len(scope) != 3:
            raise ValueError("level three")
        if frozenset(scope) in self.local:
            keys, table = self.local[frozenset(scope)]
            return restrict(table, [keys.index(k) for k in scope])
        if self.a in scope and sum(t in self.outside for t in scope) == 2:
            # Both crossing directions have the same readings in the
            # plus and minus terms, so their marginal is concentrated at 0.
            return {
                tuple(x if t == self.a else self.outside[t] if x != 3 else 0 for t in scope): w
                for (x,), w in self.singles[self.a].items()
            }
        # Inclusion-exclusion gluing of compatible pair laws.
        out = Counter()
        for i in range(3):
            j, k = (i + 1) % 3, (i + 2) % 3
            for ((x,), w), ((y, z), v) in product(
                self.singles[scope[i]].items(), self.pair(scope[j], scope[k]).items()
            ):
                tri = (x, y, z)
                out[tri[-i:] + tri[:-i]] += w * v
        for items in product(*(self.singles[t].items() for t in scope)):
            out[tuple(t[0] for t, w in items)] -= 2 * items[0][1] * items[1][1] * items[2][1]
        return nonzero(out)

    def raw(self, indices):
        scope = [self.names[i][0] for i in indices]
        ids = tuple(dict.fromkeys(scope))
        take = [ids.index(u) for u in scope]
        return {
            tuple(
                (self.offsets[i] + self.names[i][1] * t[j]) % 15
                for i, j in zip(indices, take, strict=True)
            ): w
            for t, w in self.law(ids).items()
        }
