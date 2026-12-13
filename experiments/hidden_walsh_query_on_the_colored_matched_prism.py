"""A private right interior with the public ordered cut held fixed."""
from itertools import count
from linear_positive_triples_on_a_programmable_prism import Split, linear, sorted_row


def source(m, support, sign):
    """Return ordered exact-one triples. A suppressed input is fixed to zero."""
    if not (m >= 2 and 0 <= support < (1 << m) and support.bit_count() >= 2
            and sign in (0, 1)):
        raise ValueError("need a nontrivial parity support and a sign")
    fresh = count(1)
    true, false = next(fresh), next(fresh)
    rails = [(next(fresh), next(fresh), false) for _ in range(m+1)]
    off = rails[0][0]
    rows = rails + [(true, false, false)]
    rows.extend((off, x, next(fresh)) for _, x, _ in rails[1:])
    inputs = [neg if support >> i & 1 else true
              for i, (neg, _, _) in enumerate(rails[1:])]
    left = inputs[0]
    for i, right in enumerate(inputs[1:], 1):
        result = (off if sign else true) if i == m-1 else next(fresh)
        u, v, w = next(fresh), next(fresh), next(fresh)
        rows.extend(((left, u, v), (right, v, w), (result, u, w)))
        left = result
    assert len(rows) == 5*m-1
    return tuple(rows)


def hidden_piece(m, support, sign):
    inner = Split(source(m, support, sign)*2).program
    assert linear(inner.circuit().clauses)
    triples = [sorted_row(row, inner.default, inner.marker)
               for part in inner.parts() for row in part]
    second = Split(triples, by_color=True).program
    assert second.advances(3) and linear(second.circuit().clauses)
    holes = tuple(9*i+1 for i in range(m+1))
    touched = [i for cycle in second.cycles() if set(cycle).intersection(holes)
               for i in cycle]
    assert len(touched) == len({i//3 for i in touched}) == 3*len(holes)
    return second, holes


def direct_signs(m, *, edges=None, successor=None):
    """On the numbered image, read one raw third color per inner row."""
    old = 5*m-1
    b = 2*old
    start = 162*(2*m+3)//3
    n = 162*(7*m+2)//3
    assert (edges is None) != (successor is None)
    prev = []
    for i in range(b):
        if edges is not None:
            color = edges[3*start+27*i][2]
        else:
            q = 3*(start+9*i)
            color = successor[successor[q]]//3 - 2*n
        j, rem = divmod(color-start-18*b, 9)
        assert not rem and 0 <= j < b
        prev.append(j)
    ids = {}
    for i in range(b):
        a = i
        while a not in ids:
            ids[a] = i
            a = prev[a]
        assert ids[i] == ids[a]
    ops = [2*m+2] + [2*m+3+3*j for j in range(m-1)]
    support = sum((ids[i+1] == ids[gate]) << i for i, gate in enumerate(ops))
    sign = int(ids[old-1] == ids[0])
    return support, sign


def parity(a, b):
    return (a & b).bit_count() & 1


def live_walsh(m, support, sign, alpha):
    """Signed count at guard one. A parity partition has these two counts."""
    if not 0 <= alpha < 1 << m:
        raise ValueError("outside query register")
    if not alpha:
        return 1 << (m-1)
    return (1-2*sign) << (m-1) if support == alpha else 0


def live_draw(m, support, sign, bits):
    """Use the other m-1 bits of a uniform word and solve for the pivot."""
    assert 0 <= bits < 1 << m
    return bits ^ ((support & -support) if parity(bits, support) != sign else 0)


class CandidateSpace:
    """Solve X a = 1 from classical data. Keep all free positions explicit."""
    def __init__(self, m, draws):
        basis = {}
        self.m = m
        self.consistent = True
        for row in draws:
            if not 0 <= row < 1 << m:
                raise ValueError("bad sample")
            rhs = 1
            while row:
                pivot = row.bit_length()-1
                if pivot not in basis:
                    basis[pivot] = row, rhs
                    break
                x, y = basis[pivot]
                row, rhs = row ^ x, rhs ^ y
            if not row and rhs:
                self.consistent = False
        self.equations = [(j, *basis[j]) for j in sorted(basis)]
        self.free = [j for j in range(m) if j not in basis]

    @property
    def size(self):
        return 1 << len(self.free) if self.consistent else 0

    def name(self, i):
        if not 0 <= i < self.size:
            raise ValueError("bad guess")
        a = sum(((i >> j) & 1) << p for j, p in enumerate(self.free))
        for k, x, y in self.equations:
            a |= (y ^ parity(a, x)) << k
        return a


def decide(m, draws, query):
    """One-sided classical decision. Failure on dependent samples is charged."""
    if len(draws) > m:
        raise ValueError("for a larger sample use sample_sign")
    space = CandidateSpace(m, draws)
    if space.size != 1 << (m-len(draws)):
        return 0
    return int(any(query(space.name(i)) < 0 for i in range(space.size)))


def sample_sign(m, draws):
    """If X a = 1 is inconsistent the hidden sign must be zero."""
    return int(CandidateSpace(m, draws).consistent)
