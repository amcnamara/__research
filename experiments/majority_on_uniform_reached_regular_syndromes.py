"""Hard decisions on long chains followed by ambient product decoding.

Generated order. The caller supplies the actual syndrome and the public
layout, never the error or a candidate tensor. Binary erasures are None.
"""

from functools import lru_cache
from itertools import chain

from decode_a_received_marked_regular_syndrome import representative, syndrome


def cost(received, word):
    return sum(1 if r is None else 2*(r != bit)
               for r, bit in zip(received, word, strict=True))


class LinearForms:
    def __init__(self, q):
        self.width = q
        self.distance = q//2
        self.words = tuple(tuple((j & x).bit_count() & 1 for j in range(q))
                           for x in range(q))

    @lru_cache(maxsize=4096)
    def decode(self, received):
        return next((w for w in self.words if cost(received, w) < self.distance), None)


def thresholds(received, inner):
    """Choose the same reliability cut in every outer column."""
    rows = [received[j:j+inner.width] for j in range(0, len(received), inner.width)]
    words = [inner.decode(row) for row in rows]
    weights = [inner.distance-cost(row, w) if w is not None else 0
               for row, w in zip(rows, words)]
    for threshold in sorted({0, *weights}):
        if threshold < inner.distance:
            yield tuple(w if d > threshold else None for d, w in zip(weights, words))


class Evaluation:
    """Binary-coefficient polynomial evaluations followed by all linear forms."""
    def __init__(self, q, modulus, length):
        if not (q >= 4 and q & (q-1) == 0 and q <= modulus < 2*q and 1 <= length <= q):
            raise ValueError("binary field and polynomial length")
        self.q, self.length, self.width = q, length, q*q
        self.forms = LinearForms(q)
        self.index = {w: i for i, w in enumerate(self.forms.words)}
        self.distance = (q-length+1)*(q//2)

        def product(x, y):
            total = 0
            while y:
                if y & 1:
                    total ^= x
                y >>= 1
                x <<= 1
                if x >= q:
                    x ^= modulus
            return total

        self.mul = [[product(x, y) for x in range(q)] for y in range(q)]
        self.inv = [0]+[row.index(1) for row in self.mul[1:]]
        self.powers = []
        for x in range(q):
            terms = [1]
            for _ in range(q):
                terms.append(self.mul[x][terms[-1]])
            self.powers.append(terms)

    def evaluate(self, coefficients):
        ys = []
        for x in range(self.q):
            y = 0
            for a in reversed(coefficients):
                y = self.mul[x][y] ^ a
            ys.append(y)
        return tuple(ys)

    def encoding(self, message):
        if len(message) != self.length or any(x not in (0, 1) for x in message):
            raise ValueError("message")
        return tuple(chain.from_iterable(self.forms.words[y] for y in self.evaluate(message)))

    def outer(self, symbols):
        message = self.field_coefficients(symbols)
        if message is None or any(b > 1 for b in message):
            return None
        return self.encoding(message)

    def field_coefficients(self, symbols):
        """Recover field coefficients. Callers must recheck the received cost."""
        # Berlekamp-Welch with a monic error locator. Free coefficients are zero.
        known = [(i, a) for i, a in enumerate(symbols) if a is not None]
        r = (len(known)-self.length)//2
        if r < 0:
            return None
        t = self.length+r
        pivots = {}
        for x, a in known:
            p = self.powers[x]
            row = p[:t]+[self.mul[a][b] for b in p[:r+1]]
            for j in range(t+r):
                if row[j] == 0:
                    continue
                if j not in pivots:
                    inv = self.inv[row[j]]
                    pivots[j] = [self.mul[v][inv] for v in row]
                    break
                f = self.mul[row[j]]
                row = [v ^ f[u] for v, u in zip(row, pivots[j])]
            else:
                if row[-1]:
                    return None
        out = [0]*(t+r)
        for j in sorted(pivots, reverse=True):
            row = pivots[j]
            z = row[-1]
            for i in range(j+1, t+r):
                z ^= self.mul[row[i]][out[i]]
            out[j] = z
        product, locator = out[:t], out[t:]+[1]
        message = [0]*self.length
        for j in reversed(range(self.length)):
            f = product[j+r]
            message[j] = f
            for i, u in enumerate(locator):
                product[j+i] ^= self.mul[u][f]
        if any(product):
            return None
        return tuple(message)

    @lru_cache(maxsize=4096)
    def decode(self, received):
        for guess in thresholds(received, self.forms):
            word = self.outer([self.index.get(w) for w in guess])
            if word is not None and cost(received, word) < self.distance:
                return word
        return None


class Product:
    def __init__(self, inner, outer):
        self.inner, self.outer = inner, outer
        self.width = inner.width*outer.width
        self.distance = inner.distance*outer.distance

    @lru_cache(maxsize=4096)
    def decode(self, received):
        for guess in thresholds(received, self.inner):
            columns = []
            for j in range(self.inner.width):
                c = self.outer.decode(tuple(w[j] if w is not None else None for w in guess))
                if c is None:
                    break
                columns.append(c)
            else:
                rows = tuple(zip(*columns))
                result = tuple(chain.from_iterable(rows))
                if (cost(received, result) < self.distance
                        and all(self.inner.decode(row) == row for row in rows)):
                    return result
        return None


def cube_decoder(base):
    return Product(Product(base, base), base)


def majority(layout, word):
    bits = [0]*layout.c.size
    for i, triple in enumerate(layout.triples):
        start = layout.fixed+3*layout.k*i
        for j, p in enumerate(triple):
            bits[p] = int(2*sum(word[start+j:start+3*layout.k:3]) > layout.k)
    return tuple(bits)


def read_phase(layout, rhs, decoder):
    """Return the answer bit and status. Every decline means output zero."""
    b = layout.c.size
    if decoder.width != b or decoder.distance*9 < b:
        raise ValueError("the stated radius needs ambient distance at least B/9")
    z = representative(layout, rhs)
    if z is None:
        return 0, "inconsistent"
    votes = majority(layout, z)
    word = decoder.decode(votes)
    if word is None or 9*cost(votes, word) >= b:
        return 0, "radius"
    dense = int.from_bytes(bytes(sum(bit << i for i, bit in enumerate(word[j:j+8]))
                                 for j in range(0, b, 8)), "little")
    mask = layout.lift(dense)
    if any(syndrome(layout, mask)):
        return 0, "coset"
    candidate = bytearray(a ^ b for a, b in zip(z, mask))
    if sum(candidate) > layout.t:
        return 0, "weight"
    return candidate[layout.marker], "verified"
