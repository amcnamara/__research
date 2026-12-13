"""One extra binary observation on arbitrarily coupled scalar pair equations."""

from functools import cache
from random import SystemRandom

from artin_schreier_interfaces import Field
from linear_couplings_of_hidden_quadratic_sat_factors import CoupledJoin
from semilinear_shift_grouping import bits, linear, solver


def parity(x):
    return x.bit_count() & 1


def oriented_rank(columns, height, ff, mul):
    """Return E, EG, pivot columns and det(E)^-1, with EG on pivots a unit frame."""
    basis = [[int(i == j) for j in range(height)] for i in range(height)]
    rows = [list(r) for r in zip(*columns)]
    pivots, scale = [], 1
    for j in range(len(columns)):
        k = len(pivots)
        i = next((t for t in range(k, height) if rows[t][j]), None)
        if i is None:
            continue
        pivots.append(j)
        rows[k], rows[i] = rows[i], rows[k]
        basis[k], basis[i] = basis[i], basis[k]
        scale = mul(scale, rows[k][j])
        inv = ff.power(rows[k][j], ff.order-2)
        rows[k] = [mul(inv, x) for x in rows[k]]
        basis[k] = [mul(inv, x) for x in basis[k]]
        for i in range(height):
            if i == k or not rows[i][j]:
                continue
            r = rows[i][j]
            rows[i] = [a ^ mul(r, b) for a, b in zip(rows[i], rows[k])]
            basis[i] = [a ^ mul(r, b) for a, b in zip(basis[i], basis[k])]
    return basis, rows, pivots, scale


def duplicated(u, v, support, mul):
    """Evaluate all unordered row-pair cofactors on one binary column."""
    a = b = value = 0
    for i in bits(support):
        value ^= mul(a, v[i]) ^ mul(b, u[i])
        a ^= u[i]
        b ^= v[i]
    return value


class PairLines:
    """Local alternatives {0,1}, {0,2}, {0,3}. The last equation is the observation."""

    def __init__(self, triples, rhs):
        self.triples = tuple(tuple(t) for t in triples)
        self.rhs = rhs
        self.n = n = len(self.triples)
        bound = 1 << (n+1)
        if not n or type(rhs) is not int or not 0 <= rhs < bound:
            raise ValueError("expected n positive and one n+1 bit target")
        for i, choices in enumerate(self.triples):
            if len(choices) != 3 or any(type(d) is not int or not 0 <= d < bound
                                        for d in choices):
                raise ValueError("three local binary columns per site required")
            a, b, c = choices
            if (a ^ b ^ c) & ((1 << n)-1) != (1 << i):
                raise ValueError("independent product direction missing")
        self.ff = Field((4*n-1).bit_length())
        self.mul = cache(self.ff.mul)

    def eval(self, weights):
        """One weighted sum of all line parities, in time O(n^3) field operations."""
        n, mul = self.n, self.mul
        if len(weights) != n or any(len(w) != 3 or any(not 0 <= a < self.ff.order for a in w)
                                    for w in weights):
            raise ValueError("wrong field coefficients")
        columns = []
        for options, w in zip(self.triples, weights):
            col = [0]*(n+1)
            for choice, value in zip(options, w):
                for i in bits(choice):
                    col[i] ^= value
            columns.append(col)
        u, reduced, pivots, scale = oriented_rank(columns, n+1, self.ff, mul)
        if len(pivots) < n-1:
            return 0
        value = 0
        if len(pivots) == n:
            for i in bits(self.rhs ^ ((1 << (n+1))-1)):
                value ^= u[n][i]
            pairs = [(u[i], u[n], 1) for i in range(n)]
        else:
            missing, = set(range(n)) - set(pivots)
            factors = [1]*n
            for j, col in enumerate(pivots):
                factors[col] = reduced[j][missing]
            pairs = [(u[n-1], u[n], k) for k in factors]
        for (a, b, k), choices, w in zip(pairs, self.triples, weights):
            if k:
                for col, val in zip(choices, w):
                    if val:
                        value ^= mul(mul(k, val), duplicated(a, b, col, mul))
        return mul(scale, value)

    def extract(self, weights):
        """A nonzero evaluation yields a literal local assignment, with no further randomness."""
        weights = list(weights)
        if not self.eval(weights):
            return None
        choices = []
        for j in range(self.n):
            for i in range(3):
                weights[j] = tuple(int(k == i) for k in range(3))
                if self.eval(weights):
                    choices.append(i)
                    break
            else:
                raise ArithmeticError("violated multilinearity")
        columns = [t[i] for t, i in zip(self.triples, choices)]
        solve, kernel = solver(columns)
        y = solve(self.rhs)
        if kernel or y is None:
            raise ArithmeticError("expected one completion on selected lines")
        return tuple(i+1 if y >> j & 1 else 0 for j, i in enumerate(choices))

    def witness(self, rng=None):
        rng = SystemRandom() if rng is None else rng
        return self.extract([tuple(rng.randrange(self.ff.order) for _ in range(3))
                             for _ in self.triples])


class ObservedPairs:
    """Read one affine observation in original shared labels on a recovered pair join."""

    def __init__(self, join, labels, target):
        if not isinstance(join, CoupledJoin) or target not in (0, 1):
            raise ValueError("expected a signed coupled join and a binary target")
        self.join, self.labels, self.target = join, tuple(labels), int(target)
        net, core = join.network, join.core
        if not net or any(r != 1 for r in net.ranks) or any(len(x) != 2 for x in net.inputs):
            raise ValueError("expected scalar two-input polar factors")
        positions = {v: j for j, v in enumerate(join.summary.boundary)}
        mask = 0
        for v in self.labels:
            if v not in positions:
                raise ValueError("observation names must belong to the boundary")
            mask ^= 1 << positions[v]
        if any(parity(mask & r) for _, group, _, _ in core.radical_steps for r in group):
            raise ValueError("the measurement sees an eliminated radical direction")
        n = net.rank
        constant = net.q(0)
        rhs = net.inverse(constant) ^ ((self.target ^ parity(core.origin & mask)) << n)
        triples = []
        for x, y in net.inputs:
            def col(v):
                bit = parity(mask & linear(core.basis, v))
                return net.inverse(net.q(v) ^ constant) | (bit << n)
            triples.append((col(x), col(y), col(x ^ y)))
        self.lines = PairLines(triples, rhs)

    def witness(self, rng=None):
        root = self.lines.witness(rng)
        if root is None:
            return None
        word = 0
        for j, v in enumerate(root):
            word ^= linear(self.join.network.inputs[j], v)
        answer = self.join._restore(word, 0)
        if sum(answer[v] for v in self.labels) % 2 != self.target:
            raise ArithmeticError("observed label mismatch")
        return answer
