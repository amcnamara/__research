"""A public selector with one or more local copies of each choice.

Represent cell words as bit masks. Instance producers know the source
columns. Decoders use only public sizes, histories and ordered trial data.
"""

from itertools import product

from forced_public_choices_in_two_activation_halves import Public, clean, ternary


def encode_cell(k, x, y):
    """A single encoded column in a block of 2**k-1 physical columns."""
    if k < 2 or x not in range(1 << k) or y not in range(1, 1 << k):
        raise ValueError("outside cyclic alphabet")
    successor = (y >> 1) | ((y & 1) << (k - 1))
    return (1 << k) - 1 ^ y ^ (x & successor)


def encode(k, cells, length, *, balanced):
    """Unused columns are all-zero. The final position in each cyclic
    block retains the original column, including any all-ones position.
    """
    if any(c not in range(1 << k) for c in cells):
        raise ValueError("unknown symbol")
    if balanced:
        out = tuple(encode_cell(k, x, y) for x in cells for y in range(1, 1 << k))
    else:
        out = tuple(cells)
    if len(out) > length:
        raise ValueError("too many cells")
    return out + (0,) * (length - len(out))


def missing_party(k, monomial, owners):
    """Given literal slot indices and their owners, pick an absent party.
    Constants carry owner -1. Repeated terms are harmless.
    """
    if len(monomial) >= k:
        raise ValueError("query over degree budget")
    involved = {owners.get(t, -1) for t in monomial}
    return next(i for i in range(k) if i not in involved)


class Many:
    def __init__(self, k, a, r, prefix=0):
        if k < 2 or a < 1 or r < 2 or prefix < 0:
            raise ValueError("bad dimensions")
        self.k, self.a, self.r, self.h = k, a, r, prefix
        self.length = a * r**2
        self.n = prefix + (2*k + 2)*a + 4*r - 5
        mark = prefix + 1
        cursor = iter(range(mark + 1, self.n + 1))

        def fresh(t):
            return tuple(next(cursor) for _ in range(t))

        self.flags = first, second, third = (fresh(2*a), fresh(r), fresh(r))
        self.blocks = (first,) + tuple(fresh(2*a) for _ in range(k-1))
        self.ors = []
        base = set()

        def require(*lits):
            base.update(ternary(lits, self.n))

        for group in self.flags:
            start = group[0]
            chain = fresh(len(group)-2)
            self.ors.append(chain)
            for bit, nxt in zip(group[1:-1], chain, strict=True):
                require(-start, -bit)
                require(-start, nxt)
                require(-bit, nxt)
                require(start, bit, -nxt)
                start = nxt
            require(start, group[-1])
            require(-start, -group[-1])
        assert not tuple(cursor)
        for i, x in enumerate(first):
            require(-x, mark if i >= a else -mark)
            for block in self.blocks[1:]:
                require(-x, block[i])
                require(x, -block[i])
        self.base = frozenset(base)
        self.slots = {}
        for i, block in enumerate(self.blocks):
            for b in range(2):
                step = product(block[b*a:(b+1)*a], second, third)
                for addr, cell in enumerate(step):
                    c = clean(tuple(-z for z in cell))
                    assert c not in base and c not in self.slots
                    self.slots[c] = i, b, addr

    def word(self, prefix, sign, addr):
        if len(prefix) != self.h or sign not in (0, 1) or addr not in range(self.length):
            raise ValueError("address")
        u, rem = divmod(addr, self.r**2)
        v, w = divmod(rem, self.r)
        first = self.a * sign + u
        x = list(prefix) + [sign] + [0] * (self.n - self.h - 1)
        for group, chain, pos in zip(self.flags, self.ors, (first,v,w), strict=True):
            x[group[pos]-1] = 1
            for j, t in enumerate(chain,1):
                x[t-1] = int(pos <= j)
        for block in self.blocks[1:]:
            x[block[first]-1] = 1
        return tuple(x)

    def mask(self, p, cells, *, balanced=True):
        x = [encode(self.k, t, self.length, balanced=balanced) for t in cells]
        if p.n != self.n or len(x) != 2:
            raise ValueError("wrong alphabet")
        return p.mask(self.base | {
            c for c, (i,b,j) in self.slots.items() if not (x[b][j] >> i) & 1
        })

    def accepts(self, p, prefix, trials):
        """Recover one full word per live branch, even without a code guarantee."""
        if p.n != self.n or len(prefix) != self.h or len(trials) != 2:
            raise ValueError("wrong header")
        if p.left != {q: tuple(p.rows(q)) for q in (3, 5)}:
            raise ValueError("wrong left side")
        active = []
        for b in (0,1):
            rows, pins = p.decode(trials[b])
            if pins != dict(enumerate(tuple(prefix)+(b,),1)):
                raise ValueError("history or mark changed")
            active.append(set(rows))
        if (active[0] != active[1] or not self.base <= active[0]
                or not (active[0]-self.base) <= self.slots.keys()):
            raise ValueError("wrong common part")
        eliminated = [set(), set()]
        for c in active[0]-self.base:
            _, b, j = self.slots[c]
            eliminated[b].add(j)
        answers = {}
        for b in range(2):
            for j in range(self.length):
                if j not in eliminated[b]:
                    x = self.word(prefix, b, j)
                    if not all(p.project(trials[b], x)):
                        raise ValueError("bad lift")
                    answers[b] = x
                    break
        return answers

    def higher(self, p, activation, b, selected):
        """One granted degree-k polynomial. Simulate the underlying reads."""
        mark = [1] * self.length
        for c, (i, side, addr) in self.slots.items():
            if b == side:
                mark[addr] &= 1 ^ ((activation >> p.order[c]) & 1)
        return sum(mark[j] for j in selected) & 1
