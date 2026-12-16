"""Finite guarded substitutions for CLOCK, including inactive and damaged writes.

A scan visits the gates in topological order using read multiplexers over all
cells. Two sets of workers then recompute the same bits in opposite zone
orders. No proof of a worker bit is used for the comparisons.
This is a finite gate-level test, not a simulation up to the asymptotic clock.
"""
from dataclasses import dataclass
from itertools import product


def op(code, *x):
    if code in ("0", "1"):
        assert not x
        return int(code)
    if code == "buf":
        assert len(x) == 1
        return x[0]
    a, b = x
    return {"and": a & b, "or": a | b, "xor": a ^ b,
            "andNot": a & (1-b)}[code]


@dataclass(frozen=True)
class Claim:
    out: int
    code: str
    args: tuple

    def holds(self, assignment):
        return assignment[self.out] == op(self.code, *(assignment[g] for g in self.args))

    def names(self):
        return (self.out, *self.args)


def literal(i, b):
    return Claim(i, str(b), ())


def equality(i, j):
    return Claim(i, "buf", (j,))


class Gates:
    def __init__(self):
        self.eq = []
        self.real = []

    def add(self, code, *args):
        i = len(self.eq)
        self.eq.append(Claim(i, code, args))
        self.real.append(op(code, *(self.real[g] for g in args)))
        return i

    def choose(self, flag, yes, no):
        return self.add("or", self.add("and", yes, flag), self.add("andNot", no, flag))


class Proof:
    def __init__(self, target):
        self.target = target
        self.lines = []
        self.visited = 0
        self.units = set()

    def axiom(self, i):
        self.lines.append((self.target.eq[i], ()))
        return len(self.lines) - 1

    def deduce(self, conclusion, *parents):
        assert 1 <= len(parents) <= 3
        assert all(0 <= i < len(self.lines) for i in parents)
        premises = [self.lines[i][0] for i in parents]
        names = sorted({i for c in [conclusion, *premises] for i in c.names()})
        for bits in product(range(2), repeat=len(names)):
            trial = dict(zip(names, bits))
            self.visited += 1
            if all(p.holds(trial) for p in premises) and not conclusion.holds(trial):
                raise ValueError((conclusion, trial))
        self.lines.append((conclusion, parents))
        return len(self.lines) - 1

    def value(self, i, facts):
        parents = [facts[j] for j in self.target.eq[i].args]
        facts[i] = self.deduce(literal(i, self.target.real[i]), self.axiom(i), *parents)
        self.units.add(i)

    def both(self, i, j, inputs):
        """Two axiom slots and up to two equalities, split into two implications."""
        left, right = self.target.eq[i], self.target.eq[j]
        assert left.code == right.code
        step = self.deduce(Claim(i, left.code, right.args), self.axiom(i), *inputs)
        return self.deduce(equality(i, j), step, self.axiom(j))


def source(seed):
    """All sixteen initial patterns, and an output which is always zero."""
    a = Gates()
    p, q, r, s = [a.add(str((seed >> j) & 1)) for j in range(4)]
    w = a.add("xor", p, q)
    z = a.add("xor", r, s)
    i = a.add("andNot", w, z)
    j = a.add("and", w, z)
    h = a.add("xor", i, j)
    a.add("xor", h, w)
    assert a.real[-1] == 0
    return a


def evaluator(a, zones, damaged=None):
    """The replacement of a written bit by a gate name costs exactly its equation."""
    t = Gates()
    zero = t.add("0")
    registers = [zero] * len(a.eq)
    store = {}
    commits = []
    for i, item in enumerate(a.eq):
        read = []
        for address in item.args:
            value = zero
            for j, g in enumerate(registers):
                value = t.choose(t.add(str(int(j == address))), g, value)
            read.append(value)
        value = t.add(item.code, *read)
        registers[i] = t.add("buf", value)
        store[registers[i]] = i
        commits.append(registers[i])

    # A one guard switches to the stationary run.  A zero actually starts
    # the list comparison.  The substitution will force this guard to one.
    early = t.add("buf", commits[-1])
    active = t.add("andNot", t.add("1"), early)
    prefix_end = len(t.eq)
    root = [t.add("and", g, active) for g in commits]
    silent = zero
    jobs = [(j, k) for j in range(zones) for k in range(4)]
    left, right = {}, {}

    def worker(j, k, bad):
        # Portion common to a pair. Only the second result can be damaged.
        a0 = root[(j+2*k) % 4]
        a1 = root[(j+2*k+1) % 4]
        block = [t.add("buf", a0), t.add("buf", a1)]
        block.append(t.add("xor", block[0], block[1]))
        block.append(t.add("and", block[0], block[1]))
        block.append(t.add("or", block[2], block[3]))
        block.append(t.add("xor", block[4], active if bad else zero))
        return block

    for (j, k) in jobs:
        left[j, k] = worker(j, k, False)
    compared = []
    for (j, k) in sorted(jobs, key=lambda jk: (-jk[0], jk[1])):
        old = silent
        x = left[j, k]
        y = right[j, k] = worker(j, k, damaged == (j, k))
        mismatch = t.add("xor", x[-1], y[-1])
        silent = t.add("or", old, mismatch)
        compared.append((x, y, mismatch, silent))
    t.add("or", early, silent)
    return t, store, early, prefix_end, compared


def compare(t, prefix_end, compared):
    """No worker is scored or used as a unit by the proof."""
    proof = Proof(t)
    facts = {}
    for i in range(prefix_end):
        proof.value(i, facts)
    for x, y, mismatch, silent in compared:
        parents = {}
        for i, j in zip(x, y):
            ins = [parents[g] for g in t.eq[i].args if g in parents]
            parents[i] = proof.both(i, j, ins)
        facts[mismatch] = proof.deduce(literal(mismatch, 0), proof.axiom(mismatch),
                                       parents[x[-1]])
        proof.value(silent, facts)
        assert not proof.units.intersection(x + y)
    proof.value(len(t.eq)-1, facts)
    assert proof.lines[-1][0] == literal(len(t.eq)-1, 0)
    return proof


def substituted(a, t, store, early, damage=None):
    """Each bit position is a different, possibly illegal, source valuation."""
    count = 1 << len(a.eq)
    top = (1 << count) - 1
    xs = [sum(1 << k for k in range(count) if (k >> i) & 1) for i in range(len(a.eq))]

    def bit(expr, values):
        # 1-b is implemented by xor with top in this bit-sliced calculation.
        if expr.code in ("0", "1"):
            return top * int(expr.code)
        inputs = [values[g] for g in expr.args]
        if expr.code == "andNot":
            return inputs[0] & (top ^ inputs[1])
        return op(expr.code, *inputs)

    def invalid(c, v):
        return bit(c, v) ^ v[c.out]

    guard = xs[-1]
    rep = []
    for i, c in enumerate(t.eq):
        if i in store:
            rep.append(xs[store[i]] ^ (top if damage == i else 0))
        elif i == early:
            rep.append(top)
        else:
            rep.append(bit(c, rep))

    def source_cost(i):
        return invalid(a.eq[store[i]], xs) if i in store else 0

    # Equality with the source failure mask tests *all* assignments on a write.
    for i in store:
        if i == damage:
            assert invalid(t.eq[i], rep) == (top ^ source_cost(i))
            break
        assert invalid(t.eq[i], rep) == source_cost(i)
    if damage is None:
        assert invalid(t.eq[early], rep) == (top ^ guard)
    assert rep[-1] == top
    return top, guard, rep, source_cost, invalid


def lifted(a, t, store, early, proof, damage=None):
    top, guard, rep, source_cost, invalid = substituted(a, t, store, early, damage)
    failures = []
    for j, (claim, parents) in enumerate(proof.lines):
        bad = guard & invalid(claim, rep)
        covered = 0
        if parents:
            for p in parents:
                covered |= failures[p]
        else:
            assert claim == t.eq[claim.out]
            covered = source_cost(claim.out)
        if bad & ~covered:
            assert damage == claim.out and not parents
            return False
        failures.append(bad)
    assert guard and (guard ^ top) and failures[-1] == guard
    return True


def check():
    trials = bad_writes = bad_pairs = implications = 0
    for seed in range(16):
        a = source(seed)
        t, store, early, end, pairs = evaluator(a, 5)
        assert t.real[-1] == 0
        proof = compare(t, end, pairs)
        assert lifted(a, t, store, early, proof)
        trials += len(proof.lines) * (1 << len(a.eq))
        implications += proof.visited
        for i in store:
            assert not lifted(a, t, store, early, proof, i)
            bad_writes += 1
        for loc in product(range(5), range(4)):
            t2, _, _, end2, pairs2 = evaluator(a, 5, loc)
            assert t2.real[-1] == 1
            try:
                compare(t2, end2, pairs2)
            except ValueError as err:
                assert err.args[0][0].out in pairs2[4 * (4-loc[0]) + loc[1]][0]
                bad_pairs += 1
            else:
                raise AssertionError("undetected disagreement")
    print(f"16 clocks; {len(a.eq)} source gates, {len(t.eq)} target gates, "
          f"{len(proof.lines)} proof lines each")
    print(f"{trials} line assignments, {implications} local assignments, "
          f"{bad_writes} bad writes and {bad_pairs} active disagreements exposed")


if __name__ == "__main__":
    check()
