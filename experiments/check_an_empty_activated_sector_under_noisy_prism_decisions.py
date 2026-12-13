"""Exact small laws, actual c=0 decisions and optional 16-million-spin transfers."""
from collections import Counter
from fractions import Fraction as F
from math import comb
from random import Random
from sys import argv
from types import SimpleNamespace

from check_a_merged_prism_marker_with_pinned_pool_choices import (
    CheckBundles, SignedGuard, OneSix, transpose, switched, data,
    branch_slot, local_prices, gap_one, np)
from numbered_comparison_runs_at_the_coupled_coloring_guard import (
    Layout, compile_program, read_program, verify_program_return)
from noisy_survival_at_the_merged_prism_marker import (
    MergedMarker, ShiftedFloor, NoisyPair, shifted_error, NUM)


def named(yes, inv, kind=0):
    g = switched(1, [(1,), (1 if yes else -1,)])
    p = compile_program(g.N, g.clauses, inv)
    record = data(SimpleNamespace(program=p))
    guard = SignedGuard(record, allow_rail_first=True)
    z, y = [g.positions[j]+1 for j in g.routes.branches[1]]
    u = guard.primary[z-1]
    bar = guard.rows[0][0]
    slack, = {v for row in guard.rows if u in row and bar in row
              for v in row if v not in (u, bar)}
    e = next(guard.edges[3*i, 3*i+row.index(slack)]
             for i, row in enumerate(guard.rows) if slack in row)
    x, y = [(e, branch_slot(guard, 1)),
            (record.marker, branch_slot(guard, y, inv)),
            (branch_slot(guard, 2), branch_slot(guard, z))][kind]
    edited = transpose(p, x, y)
    layout = Layout(edited.m)
    local, taps = layout.local(inv)

    def rows():
        rng = np.random.default_rng(45192)
        for block in layout.program_runs(edited):
            a = block[rng.permutation(len(block))]
            a[::2, :2] = a[::2, 1::-1].copy()
            yield a

    received = read_program(layout.n, rows(), local[::-1], taps[::-1])
    assert received == edited
    m = MergedMarker(SimpleNamespace(edit=OneSix(received)), decision=False)
    assert m.rule.constants == kind
    sizes = [m.rule.mass(i, w) for i, w in m.rule.groups()]
    assert kind+sum(sizes) == ((864576, 717121, 864578) if yes else (0, 1, 2))[kind]
    sel = m.g.lift(m.g.default)
    assert m.rec.edit.accepts(sel)
    assert verify_program_return(received, sel, False) == (0, 0)
    print("edited", inv, yes, x, y, layout.n, 30*layout.links+14, taps,
          "c", kind, "sizes", sizes, flush=True)
    return m


def scanned(m, h):
    floor = ShiftedFloor(m.rule, h)
    T = 1+m.rule.constants
    class Miss:
        def randrange(self, n):
            self.calls.append(n-int(bool(h)))
            return 0 if len(self.calls) == 1 else n-1-int(bool(h))

    rng = Miss()
    for answer in (False, True):
        rng.calls = []
        assert floor.guessed(answer, rng)
        if not answer:
            assert rng.calls == [T]
        else:
            assert rng.calls[0] == T+m.rule.advance
            sizes = [m.rule.mass(i, w) for i, w in m.rule.groups()]
            assert rng.calls[-1] == T+(sum(sizes) if sizes else m.rule.advance)
    return floor


def physical(yes, inv):
    m = named(yes, inv)
    rec = m.rec
    p = CheckBundles(rec.edit.program)
    sel = m.g.lift(m.g.default)
    assert p.verify(sel, 0) == (0, 0)
    # The first configuration in each original exposed table.
    w = gap_one(p, sel, 0) | (1 << int(np.argmax(p.old)))
    tap, sign = map(int, p.probe)
    charged = w ^ (1 << tap)
    assert ((charged >> tap) & 1) ^ sign == 1
    edge, j = divmod(tap-len(p.old), 12)
    oldbit = int(p.first[edge])
    prices = local_prices(0, oldbit, 1-oldbit)
    site = len(p.old)+12*edge
    block = (w >> site) & 4095
    assert prices[block] == -5
    gap = prices[block ^ (1 << j)] + 5
    assert gap in (1, 3, 5)
    values = np.unpackbits(np.frombuffer(
        charged.to_bytes((p.N+7)//8, "little"), dtype=np.uint8), bitorder="little")[:p.N]
    a, b, z = p.links.T
    assert np.array_equal(values[a] ^ values[b], z)
    # Two actual free-name values on the marked seed at this tap.
    probe_word = sign | (1 << 29)
    assert probe_word.bit_count() % 2 == values[tap]
    assert all((((probe_word >> k) ^ (probe_word >> (k+1))) & 1)
               == (sign if k == 0 else 0) for k in range(0, 28, 2))
    # Compressed receiver for the exercised shore and energies only.
    def lift(indices, rng):
        assert tuple(indices) == sel
        return w

    rec.labels = range(rec.edit.program.m)
    rec.shore = SimpleNamespace(lift=lift)
    rec.unit = 3**(3+len(p.first)-3-3*p.V) << p.V
    rec.fiber = SimpleNamespace(logical_count=1 << (p.N-len(p.links)),
                                probe=(tap, sign),
                                uniform_logical=lambda rng: rng.getrandbits(p.N))
    E = -len(p.old)//2-5*len(p.first)
    rec.law = SimpleNamespace(N=p.N, floor=E, energy={w:E, charged:E+gap}.__getitem__)
    trial = NoisyPair(rec)
    assert trial.charged == charged and trial.defect == gap
    assert trial.floor.h == (rec.unit-1).bit_length()+8*trial.copies*gap
    floor = scanned(m, trial.floor.h)
    print("gap, reserve exponent, vote exponent", gap, floor.h, floor.d)

    class Hot:
        def getrandbits(self, k):
            if k == p.N:
                return charged
            return 0

        def randrange(self, n):
            assert n == NUM
            return (1 << 19) if self.no else 0

    tape = Hot()
    tape.no = True
    assert trial.hot(tape) == 1
    tape.no = False
    assert trial.hot(tape) is None
    print("registered charged seed returned and removed on forced tapes", flush=True)


def majority(p, k):
    return sum(comb(k, j)*p**j*(1-p)**(k-j) for j in range(k//2+1, k+1))


def corrections():
    """Individual transcript weights, exact ties, empty sector and two polarities."""
    count = 0
    for base in (F(0), F(1, 5), F(1, 3)):
        p = majority(base, 29)
        assert p <= F(1, 32)
        for d in range(1, 8):
            buckets = Counter(x.bit_count() for x in range(1 << (2*d)))
            for true in (False, True):
                # Uniform error-position tapes, with d scaled successes on each.
                v = sum(F(mult, 4**d)*(8*p)**d*p**(r-d)*(1-p)**(2*d-r)
                        for r, mult in buckets.items() if r >= d+int(not true))
                wrong = 1-majority(1-p, 2*d) if true else majority(p, 2*d)
                assert 0 <= v == (1 << d)*wrong <= 1
                count += sum(buckets.values())
    print("majority transcripts", count)

    count = 0
    # Costs of the tilted rejection tickets under a shifted or ordinary floor.
    for n in range(2, 5):
        for c in range(3):
            for h in ((0,) if c else (1, 2, 3)):
                for W in range(c, (1 << n)-1+c):
                    for answer in (False, True):
                        rule = SimpleNamespace(p=SimpleNamespace(names=range(n)), constants=c)
                        floor = ShiftedFloor(rule, h)
                        T = W+1
                        shift = F(bool(h), 1 << h)
                        q = 1/(T+shift)
                        z = F(1, 1 << floor.margin)
                        assert z <= q <= 1-z
                        # Evaluate the exact ticket rule over the relevant fair bits.
                        den = 1 << (n+2)
                        class Bits:
                            def getrandbits(self, size):
                                if size == n+2:
                                    return self.k
                                assert size == h
                                self.used += 1
                                return self.mask >> (self.used-1) & 1
                        tape = Bits()
                        def evaluate(j):
                            floor.ticket = lambda size, rng: j
                            w = F(0)
                            for tape.mask in range(4):
                                f = tape.mask.bit_count()
                                mass = (F(1, 1<<h)**(2-f)) * ((1-F(1, 1<<h))**f)
                                hits = 0
                                for tape.k in range(den):
                                    tape.used = 0
                                    hits += floor.tilted(T, answer, tape)
                                    assert tape.used <= 2
                                w += mass*hits/den
                            return w
                        value = q*(sum(evaluate(j) for j in range(T))+shift*evaluate(T))
                        assert 0 <= value == q+z*(q-int(answer)) <= 1
                        count += 1
    print("tilted tickets", count)


def signed_check():
    count = 0
    for yes in (False, True):
        for c in (0, 1, 2):
            m = named(yes, not yes, c)
            # Small reserve to check the exact rational arithmetic on real counts.
            # The large controls replace this by the registered shift.
            h = 9 if not c else 0
            f = scanned(m, h)
            W = c+sum(m.rule.mass(i, core) for i, core in m.rule.groups())
            shift = F(bool(h), 1 << h)
            target = 1/(1+W+shift)
            wrong = 1/(1+c+shift+(0 if yes else m.rule.advance))
            beta, z = F(1, 1 << f.n), F(1, 1 << f.margin)
            for p in (F(1, 32), F(1, 101)):
                u = 1-majority(1-p, 2*f.d) if yes else majority(p, 2*f.d)
                v = (1 << f.d)*u
                early = target+u*(wrong-target)
                residual = target+(1-beta)*v*z*(target-wrong)
                assert 0 <= v <= 1 and 0 <= residual <= 1
                assert beta*residual+(1-beta)*early == target
                count += 1
            if c:
                layout = Layout(m.rec.edit.program.m)
                m.rec.unit = 3**(3+layout.spare) << layout.v
                m.rec.law = SimpleNamespace(N=layout.n)
                m.rec.fiber = SimpleNamespace(
                    logical_count=1 << (layout.n-layout.links))
                pair = NoisyPair(m.rec)
                rng = Random(408+3*yes+c)
                for _ in range(3):
                    coin = lambda: yes ^ (rng.randrange(3) == 0)
                    assert pair.draw(coin, rng) in ((0, 1), (1, 0), (0, 0), (1, 1))
                    assert f.rare(lambda: not yes if not rng.randrange(32) else yes,
                                  rng) in (True, False)
    print("signed mixture identities", count)


def active_trials():
    # Deliberately follow a rare transcript through all scaled transitions.
    class Zeros:
        def getrandbits(self, k):
            assert k == 2*d
            return transcript

        @staticmethod
        def randrange(n):
            assert n == 9
            return 0  # first step down to the absorbing boundary
    for d in (1, 12, 302):
        for true in (True, False):
            for r in (d+int(not true), 2*d):
                transcript = ((1 << r)-1) ^ (((1 << (2*d))-1) if true else 0)
                used = iter((transcript >> j) & 1 for j in range(2*d))
                assert shifted_error(d, true, lambda: next(used), Zeros())
                assert next(used, None) is None
    print("completed scaled-error tapes", 12)


if __name__ == "__main__":
    corrections()
    active_trials()
    signed_check()
    if "--heat" in argv:
        for value in (False, True):
            physical(value, value)
