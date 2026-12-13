"""A pinned support certificate and the original coordinates of all dummy flips."""

from collections import Counter
from functools import cache
from itertools import combinations, product

from normalized_cubic_slices_on_a_signed_three_sat_input import Program, holds


@cache
def signed_injections(j):
    """Uniform choice of 1+...+j colors suffices (Ciardo-Zivny, Prop. 7).

    Use integer weights on injections, ordered by pigeon. Each deletion has
    the same signed shadow. The color set is relabelled after freezing a pin.
    """
    if j == 0:
        return {(): 1}
    first = j*(j-1)//2
    result = {}
    for mask in range(1, 1 << j):
        s = mask.bit_count()
        for old, val in signed_injections(j-s).items():
            digits = iter(old)
            row = tuple(first+i if mask >> i & 1 else next(digits) for i in range(j))
            assert row not in result
            result[row] = val if s % 2 else -val
    return result


def injection_margins(j):
    t = signed_injections(j)
    assert sum(t.values()) == 1
    assert all(len(set(a)) == j and all(0 <= k < j*(j+1)//2 for k in a) for a in t)
    for i in range(j):
        marginal = Counter()
        for a, c in t.items():
            marginal[a[:i]+a[i+1:]] += c
        # Counter equality handles entries that cancelled to zero.
        assert marginal == Counter(signed_injections(j-1))
    return len(t)


class Pigeons(Program):
    def __init__(self, forced, q=23, half=22, copies=2):
        assert q >= 2
        self.q, self.forced, self.half = q, forced, half
        b, y, f = 1, 2, 3
        self.owner = [None]*6
        self.rows, self.where = [], []
        for v in product(range(2), repeat=3):
            if any(v):
                self.put(None, tuple(-(i+3) if bit else i+3 for i, bit in enumerate(v)))
        self.put(None, (b, y if forced else -y, f))

        # U_0=b, U_q=f, and U_{i-1}=X_i+U_i as an integer identity.
        # Thus no pigeon uses any color at b=0. At b=1 each uses one.
        self.lanes = []
        self.colors = {}
        for i in range(q+1):
            colors = [self.new(i) for _ in range(q)]
            flags = [b]+[self.new(i) for _ in range(q-1)]+[f]
            for j, c in enumerate(colors):
                scope = flags[j], c, flags[j+1]
                a, x, c0 = scope
                if c0 != f:
                    self.put(i, (-x, a, f))
                    self.put(i, (-c0, a, f))
                    self.put(i, (-x, -c0, f))
                    self.put(i, (-a, x, c0))
                else:
                    self.put(i, (-x, a, f))
                    self.put(i, (-a, x, f))
            self.lanes.append((colors, flags))
            for j, c in enumerate(colors):
                self.colors[c] = 1 << j
            for j, z in enumerate(flags[1:-1], 1):
                self.colors[z] = (1 << q)-(1 << j)
        for (left, _), (right, _) in combinations(self.lanes, 2):
            for a, c in zip(left, right):
                self.put(None, (-a, -c, f))
        if (self.n+len(self.rows)) % 2 == 0:
            self.put(None, self.rows[0])
        self.segments = []
        for slot in range(copies):
            free = [self.new(-slot-1) for _ in range(4*half)]
            flips = []
            for i, z in enumerate(free):
                k = i ^ int(i >= 2*half)
                flips.append((z, len(self.rows)+k-i))
                self.put(None, (b, f, -free[k]))
            self.segments.append(flips)
        assert (self.n+len(self.rows)) % 2 == 1
        self.free = {z for seg in self.segments for z,_ in seg}

    def genuine(self):
        vals = {v:0 for v in range(1, self.n+1)}
        vals[2] = self.forced
        assert all(holds(row, vals) for row in self.rows)
        return vals

    def witnesses(self, names):
        """One local injection and dummy choices for every supported label.

        For the wrong y pin the active value of b is forced. Variables 3-5
        are fixed by the first seven clauses.
        """
        fixed = {1:1, 2:1-self.forced, 3:0, 4:0, 5:0}
        for label, row in enumerate(names):
            if any(row[z] != fixed[z] for z in row.keys() & fixed.keys()):
                continue
            free, choices = {}, {}
            for z, bit in row.items():
                if z in fixed:
                    continue
                j = self.owner[z]
                if j < 0:
                    free[z] = bit
                else:
                    allowed = self.colors[z] if bit else ~self.colors[z]
                    choices[j] = choices.get(j, (1 << self.q)-1) & allowed
            assert len(choices) <= 2 and len(free) <= 1
            items = sorted(choices, key=lambda j:choices[j].bit_count())
            used = 0
            values = {}
            for j in items:
                mask = choices[j] & ~used
                if mask == 0:
                    break
                bit = mask & -mask
                used |= bit
                values[j] = bit.bit_length()-1
            else:
                yield label, (values, free)

    def evaluate(self, z, values, free):
        if z <= 5:
            return (0, 1, 1-self.forced, 0, 0, 0)[z]
        if self.owner[z] < 0:
            return free[z]
        return self.colors[z] >> values[self.owner[z]] & 1

    def changes(self, names, support):
        for segment in self.segments:
            out = []
            for d, k in segment:
                assert self.rows[k] == (1, 3, -d)
                one, both = 2*(d-1), 2*self.n+7*k+3
                mask = (one, one+1, both, both+1)
                assert all(i in support for i in mask)
                for bit in (0, 1):
                    assert names[one+bit] == {d:bit}
                    assert names[both+bit] == {1:1,3:0,d:bit}
                out.append(mask)
            yield out
