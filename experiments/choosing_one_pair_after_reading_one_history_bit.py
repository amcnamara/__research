"""An initialized positive matching. The reader knows the clock and width.
At every tick it may inspect one designated bit of SafeFind.Raw.transmit.
For a public layout and a uniform circuit, the table needs no instance data.
"""

from itertools import pairwise

from computing_a_safe_pair_by_ordering_two_earlier_links import (
    Circuit,
    avoid,
    extend,
    references,
    span,
)
from keeping_the_same_signed_matching_through_the_last_pair_reply import Setup, template


def core(n, mask):
    """Arbitrary proper ternary clauses on n >= 3 source names."""
    F = template(n)
    q = n + len(F)
    paths = {i: [] for i in range(1, q + 1)}
    k = 6 * q
    taps = []
    for i, (a, b, c) in enumerate(F):
        p = i + n + 1
        taps.append(k + 3)
        for x in [a, b, p if mask >> i & 1 else -p, a, c, -p]:
            k += 1
            paths[abs(x)].append(k if x > 0 else -k)
    J = []
    for i, P in paths.items():
        a = 6 * i - 5
        paths[i] = [a, a + 3, a + 4, *P, -a - 1, -a - 2, -a - 5]
        J.extend(avoid(x, -y) for x, y in pairwise(paths[i]))
    return Setup(k, q, tuple(J), paths, {}, tuple(taps))


def layout(S, count):
    """Restore equal separation of the two extreme positions by a
    permutation of two whole matching triples."""
    B, E = extend(S, 2 * count + 1)

    def rename(x):
        i = abs(x)
        shift = S.H * (int(4 <= i <= 6) - int(S.H + 4 <= i <= S.H + 6))
        return x + shift * (1 if x > 0 else -1)

    P = B.paths
    P[1] = list(map(rename, P[1]))
    J = []
    for t, (i, A) in enumerate(P.items()):
        assert (A[0], -A[-1]) == (6 * t + 1, 6 * t + 6)
        end = len(A) - (len(E) if i == 1 else 0)
        J.extend(avoid(x, -y) for x, y in pairwise(A[:end]))
    E = [avoid(x, -y) for x, y in pairwise(P[1][-1 - len(E) :])]
    assert len(J) + len(E) == B.H - S.n and len(E) >= 4 * count + 5
    return Setup(B.H, B.n, tuple(J), P, {}, B.switched), E


def disjunctions(C):
    """Convert the bounded fan-in truth tables to OR with complemented
    references. A reference is (node, flip)."""
    D = Circuit([], {})
    wires = {}

    def get(x):
        return (x, False) if x < 0 else wires[x]

    def inv(x):
        return x[0], not x[1]

    def join(x, y):
        return D.use(x, y, 14), False

    def meet(x, y):
        return inv(join(inv(x), inv(y)))

    for s, (i, j, c) in enumerate(C.gates):
        x, y = get(i), get(j)
        if c in (0, 15):
            t = join(x, inv(x))
            t = inv(t) if c == 0 else t
        elif c == 6:
            t = meet(join(x, y), join(inv(x), inv(y)))
        elif c == 14:
            t = join(x, y)
        else:
            terms = [
                meet(x if k & 2 else inv(x), y if k & 1 else inv(y))
                for k in range(4)
                if c >> k & 1
            ]
            t = terms[0]
            for v in terms[1:]:
                t = join(t, v)
        wires[s] = t
    D.outputs = {i: get(p) for i, p in C.outputs.items()}
    return D


def write(B, E, taps, D):
    """An ordered table with rows (address, answer0, answer1)."""
    ref, pos = references(B, taps)

    def signed(w):
        return ref[w[0]] * (-1 if w[1] else 1)

    turns = []
    for s, (x, y, c) in enumerate(D.gates):
        assert c == 14
        a, b, r, d = E[4 * s + 1 : 4 * s + 5]
        assert span(b) == span(a) + 2 and d[0] == r[0] + 1 and r[0] >= 2
        u, v = signed(x), signed(y)
        turns.extend(((u, a, b), (v, r, d), (u, b, a), (v, d, r)))
        # First name terminator of the second link in the 00 case.
        ref[s] = pos + span(a) + r[0] + 2
        pos += sum(map(span, (a, b, r, d)))
    for a in (E[0], *E[4 * len(D.gates) + 1 :]):
        turns.append((ref[-1], a, a))
        pos += span(a)
    return turns, {i: signed(w) for i, w in D.outputs.items()}, pos


def sweep(outs, i, j):
    """i and j are zero-based path ordinals, outs in path order."""
    assert 0 <= i < j < len(outs)
    return outs[i], (6 * i + 5, 6 * j, 0, 0), (6 * i, 6 * j + 5, 0, 0)


def program(turns, refs):
    """For large runs distribute this triangular table by the two indices."""
    yield from turns
    for i in range(len(refs)):
        for j in range(i + 1, len(refs)):
            yield sweep(refs, i, j)


def inspect(tape, row):
    """The entire on-line choice."""
    return row[1 + tape.read(row[0])]
