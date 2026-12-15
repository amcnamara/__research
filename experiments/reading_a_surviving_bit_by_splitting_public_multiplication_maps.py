"""Classical public r1745 reader on the original binary law, with a fair fallback.

Only the number of source names and the two signed offset lists enter 'read'.
The filter inside the signed trial uses binary PC with ordinary total-degree
limits and multilinear remainders. It does not require a flat quotient.
"""
from dataclasses import dataclass
from itertools import combinations
from secrets import randbits

from naming_a_multiparty_dnf_term_in_public_clause_activations import public_rows, verify
from one_activation_body_for_all_hashes_and_parity_masks import HashBody, parity
from passive_histories_on_a_public_noise_verifier import read_source


def support(v):
    """Indices of the 1s of a nonnegative bitset."""
    while v:
        bit = v & -v
        yield bit.bit_length()-1
        v ^= bit


def combine(a, columns):
    out = 0
    for i in support(a):
        out ^= columns[i]
    return out


def kernel(columns):
    """A basis of the right kernel, including a vector for every zero column."""
    pivots = {}
    for i, col in enumerate(columns):
        row = 1 << i
        while col:
            j = col.bit_length()-1
            if j not in pivots:
                pivots[j] = col, row
                break
            a, b = pivots[j]
            col ^= a
            row ^= b
        if not col:
            yield row


class Closure:
    """A filtered vector-space quotient of the multilinear polynomials.

    At cap d, only products whose degree before squaring down is at most d
    are allowed. Every low-degree row that arises from *any* cancellation
    is eligible. Pivoting in degree order gives exactly this closure.
    """
    def __init__(self, n, d):
        self.n, self.d = n, d
        self.monos = []
        self.ends = []
        for k in range(d+1):
            self.monos.extend(sum(1 << i for i in s)
                              for s in combinations(range(n), k))
            self.ends.append(len(self.monos))
        self.location = {m: i for i, m in enumerate(self.monos)}
        self.pivots = {}
        self.times = [[self.location[m | (1 << i)] for m in self.monos[:self.ends[-2]]]
                      for i in range(n)]

    def mul(self, p, i):
        shifts = self.times[i]
        out = 0
        for j in support(p):
            out ^= 1 << shifts[j]
        return out

    def failure(self, clause):
        p = 1
        for literal in clause:
            v = self.mul(p, abs(literal)-1)
            p = (p ^ v) if literal > 0 else v
        return p

    def add(self, p):
        queue = [p]
        while queue:
            q = queue.pop()
            while q:
                j = q.bit_length()-1
                if j not in self.pivots:
                    self.pivots[j] = q
                    if j < self.ends[-2]:
                        queue.extend(self.mul(q, i) for i in range(self.n))
                    break
                q ^= self.pivots[j]

    def reduce(self, p):
        out = 0
        while p:
            j = p.bit_length()-1
            if j in self.pivots:
                p ^= self.pivots[j]
            else:
                out ^= 1 << j
                p ^= 1 << j
        return out

    def dims(self):
        """Cumulative dimensions in this single final closure."""
        return tuple(top-sum(i < top for i in self.pivots) for top in self.ends)

    def directions(self, selector_degree):
        """All simultaneous 0/1 eigenspaces, with rectangular maps."""
        if not 0 <= selector_degree < self.d:
            raise ValueError("selector degree must leave room for multiplication")
        initial = [1 << i for i in range(self.ends[selector_degree])
                   if i not in self.pivots]
        live = {0: initial} if initial else {}
        trace = []
        for i in range(self.n):
            nxt = {}
            for x, basis in live.items():
                images = [self.reduce(self.mul(p, i)) for p in basis]
                for b in (0, 1):
                    columns = [v ^ (p if b else 0)
                               for v, p in zip(images, basis, strict=True)]
                    new = [combine(c, basis) for c in kernel(columns)]
                    if new:
                        nxt[x | (b << i)] = new
            live = nxt
            trace.append(sum(map(len, live.values())))
        assert all(y <= x for x, y in zip([len(initial)]+trace, trace))
        return live, tuple(trace)


@dataclass
class Receipt:
    profiles: tuple
    dimensions: tuple
    spaces: dict
    verified: tuple


def solve(n, clauses, equations, *, degree=3, selector=1):
    """Each affine row has the constant in bit zero and name i in bit i."""
    if degree < 3:
        raise ValueError("include the source clauses")
    c = Closure(n, degree)
    for row in clauses:
        c.add(c.failure(row))
    for row in equations:
        if not 0 <= row < 1 << (n+1):
            raise ValueError("bad equation")
        c.add(row)
    spaces, sizes = c.directions(selector)
    def yes(x):
        return (all(not parity((2*x+1) & u) for u in equations)
                and all(any((x >> (abs(v)-1) & 1) ^ (v < 0) for v in row)
                        for row in clauses))
    return Receipt(c.dims(), sizes, spaces, tuple(x for x in spaces if yes(x)))


def header(n, arms):
    """Read from the two public trials and check them against one regenerated body."""
    template = HashBody(n, ())
    clauses = sorted(read_source(template, arms[0]))
    hist = tuple(a-1 for _, a, _ in arms[0][:template.prefix])
    body = HashBody(n, clauses)
    if arms != public_rows(body, None, hist):
        raise ValueError("inconsistent signed offset lists")
    def word(i, d):
        return sum(hist[i+j] << j for j in range(d))
    w = body.width_bits
    m = word(0, w) if word(w, w) >= 4 else 0
    rows = tuple(word(2*w+j*(n+1), n+1) for j in range(m))
    return body, hist, rows, word(body.start, body.D), hist[-1]


def read(n, arms, *, degree=3, selector=1, coins=randbits):
    """Return an actual bit and an optional checked word. No forced-status oracle."""
    body, hist, rows, h, z = header(n, arms)
    evidence = solve(n, body.source, rows, degree=degree, selector=selector)
    if not evidence.verified:
        return coins(1), None, evidence
    x = evidence.verified[0]
    b = z ^ parity(h & body.field.tag(x, body.t))
    full = body.complete(hist, b, [x])
    if not verify(body, hist, b, arms[b], full):
        raise ArithmeticError("signed verification failed")
    return b, x, evidence
