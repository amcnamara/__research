"""Read every additive period of a sparse public difference.

The same triangular comparison handles formal polynomial vectors at arbitrary
binary exponents over an explicitly supplied finite field. It returns an
empty set or an anchor and additive basis over the prime field.
"""

from math import comb


class Field:
    """Base-p packed digits modulo the supplied monic irreducible.

    F = Field(p, (c0,...,c[e-1])) represents X^e + sum c_i X^i.
    Input promise: prime p, irreducible, all digits in 0..p-1.
    """

    def __init__(self, p, modulus=(0,)):
        self.p = p
        self.e = len(modulus)
        self.modulus = modulus
        self.q = p**self.e

    def digits(self, x):
        assert 0 <= x < self.q
        v = []
        for _ in range(self.e):
            x, y = divmod(x, self.p)
            v.append(y)
        return v

    def pack(self, digits):
        return sum((x % self.p) * self.p**i for i, x in enumerate(digits))

    def add(self, a, b):
        if self.p == 2:
            return a ^ b
        if self.e == 1:
            return (a + b) % self.p
        return self.pack(x+y for x,y in zip(self.digits(a), self.digits(b)))

    def mul(self, a, b):
        if self.e == 1:
            return a*b % self.p
        if not a or not b:
            return 0
        u, v = self.digits(a), self.digits(b)
        c = [0] * (2*self.e-1)
        for i, x in enumerate(u):
            for j, y in enumerate(v):
                c[i+j] += x*y
        for i in range(len(c)-1, self.e-1, -1):
            x = c[i] % self.p
            for j, y in enumerate(self.modulus):
                c[i-self.e+j] -= x*y
        return self.pack(c[:self.e])

    def power(self, a, n):
        r = 1
        while n:
            if n & 1:
                r = self.mul(r, a)
            a, n = self.mul(a, a), n//2
        return r

    def dot(self, u, v):
        r = 0
        for x, y in zip(u, v, strict=True):
            r = self.add(r, self.mul(x, y))
        return r

    def scaled_add(self, u, c, v):
        return tuple(self.add(x, self.mul(c, y)) for x,y in zip(u, v, strict=True))


def basis(F, vectors):
    rows = {}
    neg = F.p-1
    for z in vectors:
        for j in range(len(z)):
            if z[j]:
                if j not in rows:
                    t = F.power(z[j], F.q-2)
                    rows[j] = tuple(F.mul(t, x) for x in z)
                    break
                z = F.scaled_add(z, F.mul(neg, z[j]), rows[j])
    return tuple(rows.values())


def digit_rows(F, exps, shifts):
    """Columns are powers (Y+a)^j with j<p. Preserve *leading* pairs.

    Work with clusters of exponents. At a gap larger than C any surviving
    combination of the upper cluster has larger leading power than all
    terms in the next cluster. A zero upper combination vanishes exactly.
    We never compute a binomial across a large gap.
    """
    r = len(exps)
    cap = comb(r, 2)
    assert all(0 <= x < F.p for x in exps)
    floor = {}
    prev = -cap-1
    for x in sorted(set(exps)):
        if x-prev > cap:
            lo = max(0, x-cap)
        floor[x] = lo
        prev = x
    rows = {}
    for i, (u, a) in enumerate(zip(exps, shifts, strict=True)):
        power = 1
        for j in range((u-floor[u] if a else 0)+1):
            c = F.mul(comb(u, j) % F.p, power)
            if c:
                rows.setdefault(u-j, [0]*r)[i] = c
            power = F.mul(power, a)
    return [(j, tuple(rows[j])) for j in sorted(rows, reverse=True)]

def multiply(F, u, v):
    return tuple(F.mul(x, y) for x, y in zip(u, v, strict=True))


def lead(F, f, g, a):
    """Lexicographically greatest nonzero coefficient of f(X+a)-g(X)."""
    neg = F.p-1
    terms = [(u,c,a) for u,c in f.items() if c]
    terms += [(u,F.mul(c,neg),(0,)*len(a)) for u,c in g.items() if c]
    if not terms:
        return None
    assert all(len(u)==len(a) and min(u,default=0)>=0 for u,_,_ in terms)
    layers = []
    for i in range(len(a)):
        es = [u[i] for u,_,_ in terms]
        bs = [v[i] for _,_,v in terms]
        w = 1
        chunk = []
        while any(es):
            chunk.append((i,w,digit_rows(F, [e%F.p for e in es], bs)))
            es = [e//F.p for e in es]
            bs = [F.power(b,F.p) for b in bs]
            w *= F.p
        layers.extend(reversed(chunk))
    suffix = [((1,)*len(terms),)]
    for _,_,rows in reversed(layers):
        nxt = suffix[-1]
        suffix.append(basis(F,(multiply(F,v,u) for _,v in rows for u in nxt)))
    co = tuple(c for _,c,_ in terms)
    if not any(F.dot(co,v) for v in suffix.pop()):
        return None
    key = [0]*len(a)
    for i,w,rows in layers:
        nxt = suffix.pop()
        for j,v in rows:
            z = multiply(F,co,v)
            if any(F.dot(z,u) for u in nxt):
                key[i] += j*w
                co = z
                break
        else:
            raise AssertionError("missing leading row")
    return tuple(key),F.dot(co,(1,)*len(co))


def trim(F, anchor, directions, affine):
    p = F.p
    # The callback evaluates the highest disagreement at one candidate.
    # Its coefficient is prime-linear after subtraction of the offset.
    while True:
        checks = [affine(anchor)] + [affine(F.scaled_add(anchor,1,v))
                                     for v in directions]
        key = max((z[0] for z in checks if z is not None), default=None)
        if key is None:
            return anchor, tuple(directions)
        coeffs = [z[1] if z is not None and z[0]==key else 0 for z in checks]
        digits = next(t for t in zip(*(F.digits(x) for x in coeffs)) if any(t))
        offset = digits[0]
        linear = [(x-offset)%p for x in digits[1:]]
        if not any(linear):
            return None
        j = next(i for i,x in enumerate(linear) if x)
        pivot = directions[j]
        v = -pow(linear[j],-1,p)
        anchor = F.scaled_add(anchor,offset*v%p,pivot)
        directions = [F.scaled_add(u,l*v%p,pivot)
                      for i,(u,l) in enumerate(zip(directions,linear)) if i!=j]


def solve(F, n, pairs):
    """All a such that f(X+a)=g(X) formally for every (f,g)."""
    pairs = tuple(pairs)
    def test(a):
        for i,(f,g) in enumerate(pairs,1):
            entry = lead(F,f,g,a)
            if entry is not None:
                key,c = entry
                return (-i,key),c
        return None
    dirs = [tuple((j==i)*F.p**h for j in range(n))
            for i in range(n) for h in range(F.e)]
    return trim(F,(0,)*n,dirs,test)
