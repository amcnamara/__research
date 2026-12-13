"""A fixed nonconstant line and the first lead at h=1 read any scalar coefficient.

A lead receives only (start, direction, t, orbit-minimum) and returns the
single bit on lead lane 0. The promised address is the canonical first half.
"""
from itertools import combinations, product
from fractions import Fraction
from functools import lru_cache

from near_uniform_protected_syndromes_by_affine_sampling import Field, parameters


def insert(pivots, mask, rhs):
    """Eliminate by highest column, carrying a right-hand side of any binary width."""
    while mask:
        i = mask.bit_length()-1
        if i not in pivots:
            pivots[i] = mask, rhs
            return True
        row, value = pivots[i]
        mask ^= row
        rhs ^= value
    if rhs:
        raise ValueError("inconsistent system")
    return False


@lru_cache(None)
def dual(field):
    """Dual of the printed polynomial basis for the pairing low(xy)."""
    pivots = {}
    for i in range(field.width):
        mask = sum((field.mul(1 << i, 1 << j) & 1) << j for j in range(field.width))
        if not insert(pivots, mask, 1 << i):
            raise ValueError('degenerate pairing')
    # Solve in parallel for the columns of the inverse.
    inverse = []
    for j in range(field.width):
        row, value = pivots[j]
        for i in range(j):
            if row >> i & 1:
                value ^= inverse[i]
        inverse.append(value)
    result = tuple(sum((v >> i & 1) << j for j, v in enumerate(inverse)) for i in range(field.width))
    assert all(field.mul(v, 1 << j) & 1 == int(i == j)
               for i, v in enumerate(result) for j in range(field.width))
    return result


def single_row(field, z, coordinate):
    u, v = [], []
    for j in range(19):
        u.extend((0, int(j != 0)))
        v.extend((0, dual(field)[j] if j < 10 else 0))
    return (tuple(u+[z]), tuple(v+[0]), dual(field)[coordinate], 1)


def observe(field, z, lead):
    return sum(lead(*single_row(field, z, i)) << i for i in range(field.width))


def entry(row, bits):
    # Bit index of this satisfying triple within the lexicographic seven.
    ordered = sorted(map(abs, row))
    live = 0
    for w in product((0, 1), repeat=3):
        vals = dict(zip(ordered, w))
        if any(vals[abs(x)] == int(x > 0) for x in row):
            if all(vals[k] == bits[k] for k in ordered):
                return live
            live += 1
    raise ValueError("invalid corner")


@lru_cache(maxsize=8)
def printed_field(q):
    return Field(q)


def power(field, z, n):
    a = 1
    while n:
        if n & 1:
            a = field.mul(a, z)
        z = field.mul(z, z)
        n >>= 1
    return a


def geometric(field, z, n):
    """Sum of the n powers starting at exponent zero."""
    if z == 1:
        return n & 1
    return field.mul(1 ^ power(field, z, n), power(field, 1 ^ z, field.q-2))


class Panel:
    """Compile a nonadaptive linear observation basis from public triples.

    No assignment is used to select the rows. Names are sorted as in Selector.
    The default field and the fixed pigeon prefix are the public conventions.
    """

    def __init__(self, clauses, sign, *, palette=820):
        assert sign in (0, 1) and palette >= 2
        triples = tuple(tuple(r) for r in clauses)
        assert all(len(r) == 3 and len(set(map(abs, r))) == 3 and 0 not in r for r in triples)
        names = sorted({abs(x) for r in triples for x in r})
        n = len(names)
        prefix = 4+(palette+1)*(2*palette-1)
        guards = 7+(palette+1)*(4*palette-2)+(palette+1)*palette**2//2
        self.names = tuple(names)
        self.number = {i: prefix+1+j for j, i in enumerate(names)}
        y = prefix+n+1
        signed = [tuple(self.number[abs(x)]*(1 if x > 0 else -1) for x in r) for r in triples]
        signed.extend((y if sign else -y, s*(y+1), t*(y+2)) for s, t in product((1, -1), repeat=2))
        self.sites = y+2+len(signed)
        self.prefix, self.guards = prefix, guards
        self.sign, self.clauses = sign, triples
        labels = 2*self.sites+7*(guards+2*len(signed))
        d, m, Q, _ = parameters(labels, Fraction(1, 100))
        assert d == 20 and m == 649
        self.field = printed_field(Q)
        self.inputs = tuple(range(prefix+1, prefix+1+n))
        self.fixed = {1: 0, y: sign, y+1: 0, y+2: 0}
        self.features = [(i,) for i in self.inputs]+sorted(
            {g for row in signed[:-4] for g in combinations(sorted(map(abs, row)), 2)})
        self.effects = {j: [] for j in [(), *self.features]}
        for i in (*self.inputs, y, y+1, y+2):
            if i in self.fixed:
                self.effects[()].append(2*(i-1)+self.fixed[i])
            else:
                self.effects[()].append(2*(i-1))
                self.effects[i,].extend((2*(i-1), 2*(i-1)+1))
        for j, row in enumerate(signed):
            a, b, c = row
            h = y+3+j
            start = 2*self.sites+7*guards+14*j
            axes = tuple(sorted(abs(x) for x in row if abs(x) not in self.fixed))
            # Assign the missing corner by XOR of the other seven to kill
            # the degree-three coefficient, then transform downwards.
            values = {}
            for mask in range(1 << len(axes)):
                bits = self.fixed | {i: int(mask >> l & 1) for l, i in enumerate(axes)}
                if not any(bits[abs(x)] == int(x > 0) for x in row):
                    miss = mask
                    continue
                bits[h] = int(bits[abs(a)] != int(a > 0))
                values[mask] = {2*(h-1)+bits[h], start+entry((1, a, h), bits),
                                start+7+entry((-h, b, c), bits)}
            if axes:
                assert len(axes) == 3 and len(values) == 7
                total = set()
                for v in values.values():
                    total ^= v
                values[miss] = total
            for i in range(len(axes)):
                for key in values:
                    if key >> i & 1:
                        values[key] ^= values[key ^ (1 << i)]
            for key, changes in values.items():
                column = tuple(k for i, k in enumerate(axes) if key >> i & 1)
                if changes:
                    self.effects[column].extend(changes)

    def coefficients(self, z):
        f = self.field

        def weighted(positions):
            acc = 0
            for j in positions:
                acc ^= power(f, z, j)
            return acc
        base = geometric(f, power(f, z, 2), self.prefix)
        base ^= f.mul(power(f, z, 2*self.sites), geometric(f, power(f, z, 7), self.guards))
        return base ^ weighted(self.effects[()]), [weighted(self.effects[k]) for k in self.features]

    def choose(self):
        # Retain an independent set spanning all observed coefficient
        # rows. Every feature has its own nonzero selector direction.
        basis = {}
        f = self.field
        for z in range(f.q):
            base, weights = self.coefficients(z)
            for i in range(f.width):
                mask = sum((x >> i & 1) << j for j, x in enumerate(weights))
                if insert(basis, mask, 0):
                    yield single_row(f, z, i), mask, (base >> i) & 1
                if len(basis) == len(self.features):
                    return
        raise ValueError("insufficient dimension")

    def read(self, lead):
        basis = {}
        for query, mask, bias in self.choose():
            if not insert(basis, mask, lead(*query) ^ bias):
                raise ValueError('dependent observations')
        packed = 0
        for i in range(len(self.features)):
            mask, value = basis[i]
            packed |= (value ^ ((packed & mask).bit_count() & 1)) << i
        result = {k: (packed >> i) & 1 for i, k in enumerate(self.names)}
        if not all(any(result[abs(x)] == int(x > 0) for x in r) for r in self.clauses):
            raise ValueError("the observations do not decode to a legal assignment")
        return result
