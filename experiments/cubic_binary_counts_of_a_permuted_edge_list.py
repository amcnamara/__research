"""Formal binary PC arithmetic with signed AND/XOR extension definitions.

A polynomial is a set of sorted monomials, with repeated factors retained.
Every derived line is checked from earlier lines. A polynomial multiplier
spells out separate multiplications by the variables of each monomial and a
balanced sum, all charged before any cancellation. No quotient reductions.
"""
from collections import Counter

O = frozenset()
I = frozenset({()})


def var(i):
    return frozenset({(i,)})


def plus(terms):
    out = set()
    for f in terms:
        out.symmetric_difference_update(f)
    return frozenset(out)


def mul(x, y):
    out = set()
    for u in x:
        for v in y:
            out.symmetric_difference_update([tuple(sorted(u+v))])
    return frozenset(out)


def vid(x):
    (i,), = x - I
    return i


def width(x):
    return max(map(len, x), default=0)


def equal_bit(word, i):
    return word[i] if i < len(word) else O


def constant(value, length):
    assert 0 <= value < (1 << length)
    return tuple(I if value >> i & 1 else O for i in range(length))


class PC:
    def __init__(self, size, cap, dump=None):
        self.n = self.top = size
        self.cap = cap
        self.dump = dump
        self.schedule = []
        self.depth = [0]*(1+size)
        self.known = {O: 0}
        self.stats = Counter()
        self.gate = {}
        self.cache = {}
        for i in range(1, size+1):
            self.field(var(i))

    def charge(self, f):
        d = width(f)
        assert d <= self.cap
        self.stats['peak'] = max(self.stats['peak'], d)
        self.stats['lines'] += 1
        self.stats['monomials'] += len(f)

    def record(self, f, item):
        if f not in self.known:
            self.known[f] = len(self.known)
            if self.dump is not None:
                self.dump(item)

    def input(self, f, choice):
        self.charge(f)
        self.record(f, choice)
        return f

    def field(self, a):
        return self.input(a ^ mul(a, a), ('field', vid(a)))

    def show(self, target, *parents):
        if target in self.known:
            return target
        terms = []
        log = []
        for piece in parents:
            p, factor = piece if isinstance(piece, tuple) else (piece, I)
            if not p or not factor:
                continue
            idx = self.known[p]
            for mon in sorted(factor):
                q = p
                for x in mon:
                    assert 1 <= x <= self.top
                    q = mul(q, var(x))
                    self.charge(q)
                terms.append(q)
                if self.dump is not None:
                    log.append((idx, mon))
        assert terms
        while len(terms) > 1:
            nxt = []
            for i in range(1, len(terms), 2):
                s = terms[i-1] ^ terms[i]
                self.charge(s)
                nxt.append(s)
            if len(terms) % 2:
                nxt.append(terms[-1])
            terms = nxt
        assert terms[0] == target, (terms[0] ^ target, 'residual')
        self.record(target, ('sum', log))
        return target

    def name(self, op, a, b):
        # Constants and equal underlying variables use no new name.
        if op == 'xor':
            if not (a-I and b-I) or vid(a) == vid(b):
                return a ^ b
        else:
            if not a or not b:
                return O
            if a == I or b == I:
                return b if a == I else a
            if vid(a) == vid(b):
                v = a if a == b else O
                assert v ^ mul(a, b) in self.known
                return v
        i, j = vid(a), vid(b)
        u, v = (-i if () in a else i), (-j if () in b else j)
        key = (op, min(u, v), max(u, v))
        if key in self.gate:
            return self.gate[key]
        self.top += 1
        self.depth.append(max(self.depth[i], self.depth[j]) + (op == 'and'))
        self.stats[op] += 1
        self.schedule.append(key)
        z = self.gate[key] = var(self.top)
        self.input(z ^ (mul(a, b) if op == 'and' else a ^ b), key)
        self.field(z)
        return z

    def xor(self, a, b):
        return self.name('xor', a, b)

    def pair(self, a, b):
        return self.name('and', a, b)

    def parity(self, data):
        if len(data) < 2:
            return data[0] if data else O
        i = len(data)//2
        a, b = self.parity(data[:i]), self.parity(data[i:])
        z = self.xor(a, b)
        self.show(z ^ plus(data), z ^ a ^ b, a ^ plus(data[:i]), b ^ plus(data[i:]))
        return z

    def col(self, a, b, p):
        d = self.pair(a, b)
        s = self.xor(a, b)
        t = self.xor(s, p)
        e = self.pair(s, p)
        h = self.xor(d, e)
        self.show(t ^ a ^ b ^ p, t ^ s ^ p, s ^ a ^ b)
        self.show(h ^ d ^ mul(a ^ b, p), h ^ d ^ e, e ^ mul(s, p), (s ^ a ^ b, p))
        self.show(h ^ mul(a, b) ^ mul(a ^ b, p),
                  h ^ d ^ mul(a ^ b, p), d ^ mul(a, b))
        return t, h

    def add(self, A, B, length):
        key = (A, B, length)
        if key in self.cache:
            return self.cache[key]
        out = []
        carry = O
        for i in range(length):
            s, carry = self.col(equal_bit(A, i), equal_bit(B, i), carry)
            out.append(s)
        self.cache[key] = self.cache[B, A, length] = tuple(out)
        return tuple(out)

    def congruent(self, A, B, C, D, length):
        p = u = O
        for i in range(length):
            a, b, c, d = [equal_bit(w, i) for w in (A, B, C, D)]
            t, h = self.col(a, b, p)
            w, v = self.col(c, d, u)
            self.show(t ^ w, t ^ a ^ b ^ p, w ^ c ^ d ^ u, a ^ c, b ^ d, p ^ u)
            self.show(h ^ v, h ^ mul(a, b) ^ mul(a ^ b, p),
                      v ^ mul(c, d) ^ mul(c ^ d, u),
                      (a ^ c, b ^ p), (b ^ d, c ^ p), (p ^ u, c ^ d))
            p, u = h, v

    def triple(self, a, b, c, p, q):
        # Inner sum s, inner and outer carries h and k.
        d, e, f = self.pair(a, b), self.pair(a, c), self.pair(b, c)
        s, h = self.col(a, b, p)
        t, k = self.col(s, c, q)
        S = s ^ a ^ b ^ p
        H = h ^ d ^ mul(a ^ b, p)
        K = k ^ mul(s, c ^ q) ^ mul(c, q)
        self.show(t ^ a ^ b ^ c ^ p ^ q, S, t ^ s ^ c ^ q)
        self.show(h ^ k ^ d ^ e ^ f ^ mul(a ^ b ^ c, p ^ q) ^ mul(p, q),
                  H, K, (S, c ^ q), e ^ mul(a, c), f ^ mul(b, c))
        # Remove the cubic terms before multiplying either equation again.
        HS = self.show(mul(h, s) ^ mul(d, p),
                       (H, s), (S, d ^ mul(a ^ b, p)), (d ^ mul(a, b), a ^ b),
                       (a ^ mul(a, a), b ^ p), (b ^ mul(b, b), a ^ p),
                       (p ^ mul(p, p), a ^ b))
        HC = self.show(mul(h, c) ^ mul(d, c) ^ mul(e ^ f, p),
                       (H, c), (e ^ mul(a, c), p), (f ^ mul(b, c), p))
        self.show(mul(h, k) ^ mul(mul(d, c), p ^ q) ^ mul(d ^ e ^ f, mul(p, q)),
                  (K, h), (HS, c ^ q), (HC, q))
        return t, h, k

    def exchange(self, A, B, C, length):
        """Prove (A+B)+C=(A+C)+B in the specified low columns."""
        p = q = u = v = O
        for i in range(length):
            a, b, c = [equal_bit(w, i) for w in (A, B, C)]
            t, h, k = self.triple(a, b, c, p, q)
            w, j, l = self.triple(a, c, b, u, v)
            d, e, f = self.pair(a, b), self.pair(a, c), self.pair(b, c)
            X, Y = a ^ b ^ c, d ^ e ^ f
            P, Q = p ^ q ^ u ^ v, mul(p, q) ^ mul(u, v)
            self.show(t ^ w, t ^ X ^ p ^ q, w ^ X ^ u ^ v, P)
            self.show(h ^ k ^ j ^ l, h ^ k ^ Y ^ mul(X, p ^ q) ^ mul(p, q),
                      j ^ l ^ Y ^ mul(X, u ^ v) ^ mul(u, v), (P, X), Q)
            dc, eb = mul(d, c), mul(e, b)
            eq = self.show(dc ^ eb, (d ^ mul(a, b), c), (e ^ mul(a, c), b))
            self.show(mul(h, k) ^ mul(j, l),
                      mul(h, k) ^ mul(dc, p ^ q) ^ mul(Y, mul(p, q)),
                      mul(j, l) ^ mul(eb, u ^ v) ^ mul(Y, mul(u, v)),
                      (eq, u ^ v), (P, dc), (Q, Y))
            p, q, u, v = h, k, j, l

    def rectangle(self, A, B, C, D, length):
        # Reassociate through two three-word prefixes and add the same D.
        AB, CD = self.add(A, B, length), self.add(C, D, length)
        AC, BD = self.add(A, C, length), self.add(B, D, length)
        X, Y = self.add(AB, C, length), self.add(AC, B, length)
        self.exchange(C, D, AB, length)
        self.exchange(A, B, C, length)
        self.congruent(X, D, Y, D, length)
        self.exchange(B, D, AC, length)
        U, V = self.add(AB, CD, length), self.add(AC, BD, length)
        for a, b, c, d in zip(U, self.add(X, D, length), self.add(Y, D, length), V):
            self.show(a ^ d, a ^ b, b ^ c, c ^ d)

    def count(self, xs):
        assert xs and len(xs) & (len(xs)-1) == 0
        if len(xs) == 1:
            return tuple(xs)
        i = len(xs)//2
        return self.add(self.count(xs[:i]), self.count(xs[i:]), len(xs).bit_length())

    def compare(self, A, B):
        """Distinct occurrence IDs for every position, including padded zeroes."""
        assert len(A) == len(B) and Counter(A) == Counter(B)
        groups = {}
        for i, value in enumerate(A):
            groups.setdefault(value, []).append(i)
        source = tuple(range(len(A)))
        goal = tuple(groups[x].pop() for x in B)

        def color(red, blue):
            mate = {}
            for seq in (red, blue):
                for i in range(0, len(seq), 2):
                    a, b = seq[i:i+2]
                    mate.setdefault(a, []).append(b)
                    mate.setdefault(b, []).append(a)
            tag = {}
            for i in red:
                if i in tag:
                    continue
                stack = [(i, 0)]
                while stack:
                    u, t = stack.pop()
                    if u in tag:
                        assert tag[u] == t
                        continue
                    tag[u] = t
                    stack.extend((v, 1-t) for v in mate[u])
            return tag

        def split(seq, tag):
            if len(seq) == 2:
                i, j = seq if not tag[seq[0]] else seq[::-1]
                x, y = (A[i],), (A[j],)
                return self.add(x, y, 2), x, y
            size = len(seq).bit_length()
            mid = len(seq)//2
            L, a, b = split(seq[:mid], tag)
            R, c, d = split(seq[mid:], tag)
            raw = self.add(L, R, size)
            l, r = self.add(a, b, size-1), self.add(c, d, size-1)
            x, y = self.add(a, c, size-1), self.add(b, d, size-1)
            self.congruent(L, R, l, r, size)
            self.rectangle(a, b, c, d, size)
            for p, q, u in zip(raw, self.add(l, r, size), self.add(x, y, size)):
                self.show(p ^ u, p ^ q, q ^ u)
            return raw, x, y

        def rec(src, dst):
            if len(src) <= 2 or src == dst:
                return
            tag = color(src, dst)
            L, a, b = split(src, tag)
            R, c, d = split(dst, tag)
            for t in range(2):
                rec(tuple(i for i in src if tag[i] == t),
                    tuple(i for i in dst if tag[i] == t))
            size = len(src).bit_length()
            self.congruent(a, b, c, d, size)
            for p, q, u, v in zip(L, self.add(a, b, size), self.add(c, d, size), R):
                self.show(p ^ v, p ^ q, q ^ u, u ^ v)

        rec(source, goal)
        assert all(a ^ b in self.known for a, b in zip(self.count(A), self.count(B)))
