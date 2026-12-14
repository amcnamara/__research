"""Keep each original multiplier-list law while covering on every fair tape.

The ordinary complete-cycle sampler below has deterministic random access.
No list of the exponentially many fair tapes or of all possible prefixes
is stored. A local table of size exponential in symbol length is used.
"""
from collections import Counter, deque
from itertools import product

from coupled_demand_multipliers_with_correct_prime_laws import quotient


def reserved_table(arms):
    """Reserve pairs covering unilaterally, then augment the remaining flow."""
    three, five = arms
    s = three.upper.size
    X, Y = [list(product(range(q), repeat=s))[1:] for q in (3, 5)]
    n, m = len(X), len(Y)
    left = [three.word(x) for x in X]
    right = [five.word(y) for y in Y]
    A = [i for i, w in enumerate(left) if all(w)]
    B = [j for j, w in enumerate(right) if all(w)]
    k = min(len(A)*(m//4), len(B)*(n//4))
    if not k:
        raise ValueError("this repair needs a positive reserve")
    result = [(X[A[i % len(A)]], Y[B[i % len(B)]]) for i in range(k)]
    row = [m]*n
    col = [n]*m
    for h in range(k):
        row[A[h % len(A)]] -= 1
        col[B[h % len(B)]] -= 1
    allowed = [[j for j, b in enumerate(right) if all(u or v for u, v in zip(a, b, strict=True))]
               for a in left]
    # Alternating paths on residual edges only. The reserve stays fixed.
    flow = [Counter() for _ in range(m)]
    for start in range(n):
        while row[start]:
            queue = deque([start])
            back = {start: None}
            while queue:
                u = queue.popleft()
                if u < 0 and col[~u]:
                    break
                neighbors = (~j for j in allowed[u]) if u >= 0 else (i for i in flow[~u] if flow[~u][i])
                for v in neighbors:
                    if v not in back:
                        queue.append(v)
                        back[v] = u
            else:
                raise ArithmeticError("no augmenting path")
            row[start] -= 1
            col[~u] -= 1
            while u != start:
                v = back[u]
                if u < 0:
                    flow[~u][v] += 1
                else:
                    flow[~v][u] -= 1
                u = v
    for j, counter in enumerate(flow):
        for i, value in counter.items():
            result.extend([(X[i], Y[j])]*value)
    assert len(result) == n*m
    assert Counter(x for x, _ in result) == Counter(dict.fromkeys(X, m))
    assert Counter(y for _, y in result) == Counter(dict.fromkeys(Y, n))
    return k, result


class EveryTape:
    """Arm and Coupling use the original public upper and lower sections.

    Use the order of the original Coupling on the incomplete period by
    default. Set five_fast=False for the other paired radix convention.
    """

    def __init__(self, law, five_fast=True):
        self.law = law
        self.five_fast = five_fast
        self.r = law.radix
        self.m = law.size
        self.k, self.table = reserved_table(law.arms)
        self.per = self.r**law.d*self.k**(law.D-law.d)
        self.bits = (self.m-1).bit_length()+law.D*len(law.arms[0].y)
        self.cycles, self.tail = divmod(1 << self.bits, self.m)
        self.cut = self.cycles*self.m
        if self.cycles*self.per < self.tail:
            raise ValueError("insufficient complete cycles")

    def raw_pair(self, h):
        a, b = self.law.arms
        if self.five_fast:
            i, j = divmod(h, 5**b.upper.size-1)
        else:
            j, i = divmod(h, 3**a.upper.size-1)
        return a.upper.vector(1+i), b.upper.vector(1+j)

    def original(self, index):
        return tuple(zip(*(self.raw_pair(index//self.r**i % self.r) for i in range(self.law.D))))

    def period(self, index):
        d = self.law.d
        parts = []
        for i in range(self.law.D):
            index, h = divmod(index, self.r)
            parts.append(self.raw_pair(h) if i < d else self.table[h])
        pair = []
        for arm, symbols in zip(self.law.arms, zip(*parts), strict=True):
            f, _ = arm.extend(symbols[:d])
            pair.append(symbols[:d]+tuple(quotient(arm.upper, z, g)
                        for z, g in zip(symbols[d:], f[d:], strict=True)))
        return tuple(pair)

    def donor(self, index):
        if not 0 <= index < self.tail:
            raise ValueError("not a tail index")
        value = 0
        for i in range(self.law.D):
            index, h = divmod(index, self.r if i < self.law.d else self.k)
            value += h*self.r**i
        return index*self.m+value

    def partner(self, tape):
        if not 0 <= tape < (1 << self.bits):
            raise ValueError("tape out of range")
        if tape >= self.cut:
            return self.donor(tape-self.cut)
        cycle, v = divmod(tape, self.m)
        rank = 0
        place = 1
        for i in range(self.law.D):
            v, h = divmod(v, self.r)
            radix = self.r if i < self.law.d else self.k
            if h >= radix:
                return tape
            rank += h*place
            place *= radix
        rank += cycle*place
        return self.cut+rank if rank < self.tail else tape

    def before(self, tape):
        return self.period(tape % self.m) if tape < self.cut else self.original(tape-self.cut)

    def sample(self, tape):
        """Exchange the whole quinary list under an involution of tapes."""
        partner = self.partner(tape)
        pair = self.before(tape)
        return pair if partner == tape else (pair[0], self.before(partner)[1])
