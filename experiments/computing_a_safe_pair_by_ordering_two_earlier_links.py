"""An initialized matching. A precomputed table reads two individual bits
of the serialized inventory at each step. No witness is on the rule tape.
"""

from bisect import bisect_right
from dataclasses import dataclass
from itertools import pairwise
from math import isqrt

from choosing_one_pair_on_a_fixed_matching_of_positive_triples import (
    avoid,
    clause,
    holds,
    matching,
)
from keeping_the_same_signed_matching_through_the_last_pair_reply import Setup


def span(edge):
    return edge[0] + edge[1] + 5


def raw(edge, j):
    """Serialize one Ban including its list entry marker."""
    i, k, a, b = edge
    if j == 0:
        return 1
    if j <= i + 1:
        return int(j <= i)
    if j <= i + k + 2:
        return int(j <= i + k + 1)
    assert j < span(edge)
    return (a, b)[j - (i + k + 3)]


class Tape:
    """Random access to H and the current history without allocating unary
    names. Reference ±(position+1) also specifies a fixed complement."""

    def __init__(self, H, J):
        self.H = H
        self.J = list(J)
        pos = [H + 1]
        for e in J:
            pos.append(pos[-1] + span(e))
        self.pos = pos
        self.reads = 0

    def add(self, e):
        self.J.append(e)
        self.pos.append(self.pos[-1] + span(e))

    def read(self, p):
        self.reads += 1
        a = abs(p) - 1
        i = bisect_right(self.pos, a) - 1
        assert 0 <= i < len(self.J)
        return raw(self.J[i], a - self.pos[i]) ^ int(p < 0)


def order_bit(a, b, start):
    """A fixed wire that reads zero for a first, one for b first."""
    i, j, _, _ = a
    x, y, _, _ = b
    assert (i, j) != (x, y)
    off = 1 + min(i, x) if i != x else 2 + i + min(j, y)
    assert raw(a, off) != raw(b, off)
    return (start + off + 1) * (1 - 2 * raw(a, off))


@dataclass
class Circuit:
    # negative index -i-1 denotes input i, nonnegative index denotes a gate
    gates: list
    outputs: dict

    def use(self, x, y, table):
        self.gates.append((x, y, table))
        return len(self.gates) - 1

    def plus(self, x, y):
        return self.use(x, y, 6)


def extend(S, T):
    """Add one more closing pair around a continuation of path 1. The old
    closure itself remains intact. No transition has yet been written."""
    H = 4608 * (isqrt((S.H + 6 + 2 * T - 1) // 4608) + 1) ** 2
    a = S.H + 1
    P = S.paths.copy()
    P[1] = P[1][:3] + [a, a + 3, a + 4] + P[1][3:]
    J = tuple(avoid(i, -j) for path in P.values() for i, j in pairwise(path))
    W = [P[1][-1]]
    W.extend(-i if i % 3 == 0 else i for i in range(a + 6, H + 1))
    W.extend([-a - 1, -a - 2, -a - 5])
    extra = [avoid(i, -j) for i, j in pairwise(W)]
    P[1] = P[1] + W[1:]
    assert len(extra) >= 2 * T and len(J) + len(extra) + S.n == H
    return Setup(H, S.n, J, P, {}, S.switched), extra


def references(B, taps):
    """First incident sign field of each desired marker. B is the zero layout."""
    names = set(taps)
    found = {}
    pos = B.H + 1
    for edge in B.J:
        i, j, s, t = edge
        z = pos + span(edge)
        if i + 1 in names:
            found.setdefault(i + 1, (z - 1) * (1 - 2 * s))
        if j + 1 in names:
            found.setdefault(j + 1, z * (1 - 2 * t))
        pos = z
    return {-k - 1: found[v] for k, v in enumerate(taps)}, pos


def schedule(B, E, taps, C):
    """Fixed before the actual instance. A turn is (address,address,4 answers).
    Entries are indexed by the two measured bits. Negative addresses encode
    a complement and need no further probe."""
    ref, pos = references(B, taps)
    turns = []
    for s, (i, j, flags) in enumerate(C.gates):
        a, b = E[2 * s : 2 * s + 2]
        for z in range(2):
            bank = tuple((a, b)[z ^ ((flags >> k) & 1)] for k in range(4))
            turns.append((ref[i], ref[j], bank))
        ref[s] = order_bit(a, b, pos)
        pos += span(a) + span(b)
    for a in E[2 * len(C.gates) :]:
        turns.append((ref[-1], ref[-1], (a,) * 4))
        pos += span(a)
    boundary = len(turns)
    for i, j in pairwise(B.paths):
        left = B.paths[i]
        right = B.paths[j]
        # Constant x is sent to zero by reversing and complementing when x=1.
        choices = tuple(
            avoid(-abs(left[0 if a else -1]), -abs(right[-1 if b else 0]))
            for a in range(2)
            for b in range(2)
        )
        turns.append((ref[C.outputs[i]], ref[C.outputs[j]], choices))
    assert len(B.J) + len(turns) == B.H - 1
    return turns, boundary, pos


def reply(row, tape):
    a, b, answers = row
    return answers[2 * tape.read(a) + tape.read(b)]


def recover(H, J):
    """Read the final chain, trying its two constant readings.
    The usual caller also has H-1 nonconstant cuts to check."""
    adj = [[] for _ in range(H)]
    for i, j, a, b in J:
        adj[i].append((j, a, b))
        adj[j].append((i, b, a))
    assert len(J) == H - 1 and all(1 <= len(g) <= 2 for g in adj)
    p = next(i for i, r in enumerate(adj) if len(r) == 1)
    last = -1
    V = [None] * H
    r = adj[p]
    while r:
        ((q, a, b),) = r
        assert V[p] is None or V[p] == 1 - a
        V[p] = 1 - a
        assert V[q] is None
        V[q] = b
        last, p = p, q
        r = [e for e in adj[p] if e[0] != last]
    assert None not in V
    for y in (tuple(V), tuple(1 - v for v in V)):
        assert holds(y, (clause(*b) for b in J))
        if holds(y, matching(H)):
            return y
