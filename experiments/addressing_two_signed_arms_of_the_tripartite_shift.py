"""Signed tripartite equations indexed by a late request and an arm bit."""
from itertools import product

from forced_public_choices_in_two_activation_halves import ternary
from naming_a_multiparty_dnf_term_in_public_clause_activations import (
    Certificate, Stage, rhs, slot, verify,
)


class Shift(Certificate):
    """Fixed table of public targets, all unknown values on unary slots."""

    def __init__(self, m, width, offsets, h):
        if m < 2 or m & (m-1) or h < 0 or width < 1:
            raise ValueError("invalid powers")
        self.m, self.width, self.q, self.prefix = m, width, 1 << width, h
        self.offsets = tuple(offsets)
        if len(offsets) != m**3 or any(not 0 <= a < self.q for a in offsets):
            raise ValueError("invalid table")
        self.n = self.mark = h+1
        self.ops, self.lookup, self.addr, self.banks = [], [], [], {}
        self.const = self.fresh("true")
        self.requirements = [(self.const,)]
        # In each branch we only need to certify one matching triple.
        ijk = tuple(self.guess(m) for _ in range(3))
        fixed = Stage(1, m**3, 1, self.q-1, self.offsets)
        target = self.color(sum(ijk, ()), fixed)
        values = [self.request(p, addr) for p, addr in enumerate(ijk)]
        total = self.plus(self.plus(*values[:2], width), values[2], width)
        self.require(self.equal(total, target))
        rows = set()
        for c in self.requirements:
            c = set(c)
            if not any(-v in c for v in c):
                rows.update(ternary(tuple(c), self.n))
        self.base = frozenset(rows)
        assert not self.base.intersection(self.banks)
        assert len(self.banks) == 12 * m * width * 2**h
        self.locations = {self.n+slot(self.n, c): c for c in self.base | self.banks.keys()}
        assert len(self.locations) == len(self.base)+len(self.banks)

    def request(self, part, idx):
        # Address in order of index, history, arm. A variable clause excludes
        # precisely the row containing the opposite guessed word bit.
        value = self.guess(self.q)
        x, y, z = self.parts(idx + tuple(range(1, self.mark+1)), self.width)
        flags = self.flags(x)
        for digit, name in enumerate(value):
            for t, wire in enumerate((-name, name)):
                first = [self.land(v, wire) for v in flags]
                for (i, a), (j, b), (k, c) in product(enumerate(first),
                                                       enumerate(y), enumerate(z)):
                    position = i + len(flags)*(j + len(y)*k)
                    request, index = divmod(position, self.m)
                    arm, history = divmod(request, 1 << self.prefix)
                    row = tuple(sorted((-a, -b, -c), key=abs))
                    assert row not in self.banks
                    self.banks[row] = (history, arm, part, index, digit, t)
        return value

    def history(self, i):
        if i not in range(1 << self.prefix):
            raise ValueError("history out of range")
        return tuple((i >> j) & 1 for j in range(self.prefix))

    def active(self, inputs):
        if (len(inputs) != 1 << self.prefix or
                any(len(pair) != 2 for pair in inputs) or
                any(len(parts) != 3 for pair in inputs for parts in pair) or
                any(len(w) != self.m or any(not 0 <= x < self.q for x in w)
                    for pair in inputs for parts in pair for w in parts)):
            raise ValueError("malformed file")
        return self.base | {c for c, (i, b, p, j, d, t) in self.banks.items()
                            if (inputs[i][b][p][j] >> d & 1) != t}

    def decode_at(self, trials, i):
        history = self.history(i)
        if len(trials) != 2 or trials[0][self.mark:] != trials[1][self.mark:]:
            raise ValueError("inconsistent shared body")
        for b, trial in enumerate(trials):
            if trial[:self.mark] != tuple((j, a+1, a+1)
                                          for j, a in enumerate((*history, b))):
                raise ValueError("wrong activation")
        last, gates, words = self.n-1, 0, {}
        for pos, left, right in trials[0][self.mark:]:
            c = self.locations.get(pos)
            if pos <= last or c is None or rhs(c, True) != (left, right):
                raise ValueError("bad position or offset")
            last = pos
            if c in self.base:
                gates += 1
            else:
                *key, t = self.banks[c]
                if tuple(key) in words:
                    raise ValueError("both values excluded")
                words[tuple(key)] = 1-t
        if gates != len(self.base) or 2*len(words) != len(self.banks):
            raise ValueError("incomplete file")
        return tuple(tuple(tuple(sum(words[i, b, p, j, d] << d for d in range(self.width))
                                 for j in range(self.m)) for p in range(3)) for b in (0, 1))

    def solutions(self, parts):
        for a, b, c in product(range(self.m), repeat=3):
            values = parts[0][a], parts[1][b], parts[2][c]
            if sum(values) % self.q == self.offsets[a+self.m*(b+self.m*c)]:
                yield (a, b, c, *values)

    def receive(self, trials, i):
        history = self.history(i)
        for b, parts in enumerate(self.decode_at(trials, i)):
            for proof in self.solutions(parts):
                word = self.complete(history, b, proof)
                if not verify(self, history, b, trials[b], word):
                    raise ValueError("bad lift")
                yield b, proof, word
