"""Move a GL challenge through one shared old tag and two exposed roots.

The solver sees the layouts and coefficient arrays only. Independent checks
compare *all* prefix values with fixed bits of the actual verification words.
The separate signed full replay checks the reduced odd-power bodies.
"""
from collections import Counter
from itertools import product
from functools import reduce
from operator import xor
from random import Random


def bit(x, i):
    return x >> i & 1


def scalar(x, y):
    return (x & y).bit_count() & 1


def solve(columns, target, rows):
    """One vector with these binary column images, only if the map is onto."""
    basis = {}
    for j, v in enumerate(columns):
        coeff = 1 << j
        while v:
            i = v.bit_length() - 1
            if i not in basis:
                basis[i] = v, coeff
                break
            b, m = basis[i]
            v ^= b
            coeff ^= m
    if len(basis) != rows:
        return None
    coeff = 0
    while target:
        b, m = basis[target.bit_length() - 1]
        target ^= b
        coeff ^= m
    return coeff


class Layout:
    """Each share block consists of v prefixes followed by its running total.

    v includes the constant column. Position zero in each share is its
    own fresh bit. The first running total is a copy. All other old
    coordinates are unchanged by a shift and can be added on either side.
    """
    def __init__(self, v, blocks, length, outer, rng):
        self.v, self.blocks, self.length, self.outer = v, blocks, length, outer
        self.n = blocks * length
        self.first = v * self.n
        self.width = self.first + self.n
        self.coeffs = [rng.getrandbits(outer) for _ in range(self.width)]
        # Store arrays by type for convenient slicing, but walk the
        # actual physical order when pricing an outer prefix.
        self.order = [i for j in range(self.n)
                      for i in (*range(j*v, (j+1)*v), self.first+j)]

    def occupied(self, step):
        """An individual old site or a measured prefix stopping at this site."""
        j = step // self.v if step < self.first else step - self.first
        return j // self.length

    def steer(self, block):
        a, b = block * self.length, (block + 1) * self.length
        # u_j, the jth cumulative total, does not change before a, and
        # shifts after b. The internal totals in this block are not tapped.
        # To control their effect on all outer rows, include EACH internal
        # running total's column in the contribution of preceding shares.
        tail = reduce(xor, self.coeffs[self.first+b:], 0)
        columns = []
        for i in range(self.v):
            images = []
            for j in range(a, b):
                mask = reduce(xor, self.coeffs[j*self.v+i:(j+1)*self.v], 0)
                mask ^= reduce(xor, self.coeffs[self.first+j:self.first+b], 0)
                images.append(1 | (mask << 1))
            s = solve(images, 1 | (tail << 1), self.outer + 1)
            if s is None:
                return None
            columns.append(s << a)
        return columns

    def prefix_masks(self, columns):
        """All v-bit slopes, to check whether one scalar bit suffices."""
        slopes = [0] * self.width
        full = (1 << self.v) - 1
        for j in range(self.n):
            for i in range(self.v):
                slopes[self.v*j+i] = (0 if not i else slopes[self.v*j+i-1]) ^ (
                    bit(columns[i], j) << i)
            slopes[self.first+j] = (0 if not j else slopes[self.first+j-1]) ^ (
                slopes[self.v*j+self.v-1])
        assert slopes[-1] == full
        return slopes

    def explicit(self, masks, word):
        ans, totals = [], []
        t = 0
        for m in masks:
            w = 0
            for i in range(self.v):
                w ^= bit(m & word, i)
                ans.append(w)
            t ^= w
            totals.append(t)
        return ans + totals

    def measured(self, old, update=0):
        z = 0
        ans = []
        for i in self.order:
            x = old[i]
            c = self.coeffs[i] ^ (update if i == self.width-1 else 0)
            z ^= c * x
            ans.append(z)
        return ans


def verify():
    rng = Random(71741)
    v, blocks, length, outer = 5, 5, 40, 25
    L = Layout(v, blocks, length, outer, rng)
    base = [rng.getrandbits(v) for _ in range(L.n)]
    p0 = reduce(xor, base)
    lifted = [L.steer(b) for b in range(blocks)]
    assert all(lifted)
    count = 0
    inconsistent = 0
    for b, columns in enumerate(lifted):
        slopes = L.prefix_masks(columns)
        full = (1 << v) - 1
        assert all(s in (0, full) for j, s in enumerate(slopes) if L.occupied(j) != b)
        # Some choices expose earlier running totals that depend on
        # particular unknown input bits. Check that the selected block
        # really must be excluded.
        inconsistent += sum(s not in (0, full) for s in slopes)
        for r in range(outer):
            acc = 0
            for j in L.order:
                if bit(L.coeffs[j], r):
                    acc ^= slopes[j]
                if L.occupied(j) != b:
                    assert acc in (0, full), (b, j, r, acc)
            assert acc == 0
        for p in range(1 << v):
            delta = p ^ p0
            masks = [x ^ sum(bit(c, j) << i for i, c in enumerate(columns) if bit(delta, i))
                     for j, x in enumerate(base)]
            assert reduce(xor, masks) == p
            for raw in range(1 << (v-1)):
                X = raw*2+1
                old, new = L.explicit(base, X), L.explicit(masks, X)
                assert new[-1] == scalar(X, p)
                assert [x ^ y for x, y in zip(old, new)] == [
                    scalar(s, X & delta) for s in slopes]
                A, B = (L.measured(new, t) for t in (0, 1))
                assert A[-1] == L.measured(old)[-1]
                assert B[-1] == A[-1] ^ scalar(X, p)
                count += 1
    assert inconsistent
    print('shifts', count, 'partial slopes', inconsistent)
    # Moving all totals to the end while keeping this solve would leak a
    # mixed, unguessed direction between the two portions of the block.
    wrong = L.prefix_masks(lifted[0])
    assert L.occupied(200) != 0
    assert reduce(xor, (wrong[j] for j in range(201) if L.coeffs[j] & 1)) == 22
    # A pair of masks with redirected columns is a bijection, conditional
    # on the sum. Exhaust the coefficient law separately at small width.
    short = Layout(2, 1, 4, 1, Random(196))
    c = short.steer(0)
    assert c is not None
    for p in range(4):
        tally = Counter()
        for r in product(range(4), repeat=4):
            z = p ^ reduce(xor, r)
            u = tuple(x ^ sum(bit(w, j) << i for i, w in enumerate(c) if bit(z, i))
                      for j, x in enumerate(r))
            tally[u] += 1
        assert len(tally) == 64 and set(tally.values()) == {4}
        assert all(reduce(xor, u) == p for u in tally)
    print('balanced', 4*4**4)


if __name__ == '__main__':
    verify()
