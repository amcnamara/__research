"""Independent stream inspection prices, propagation certificates and late SAT counts."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from types import SimpleNamespace

from check_both_physical_signs_of_the_guarded_prism_replacement import (
    carrier, covers, models, switch, two_taps,
)
from linear_positive_triples_on_a_programmable_prism import linear_marker
from reaching_a_late_exhaustive_search_on_the_guarded_prism import (
    LatePair, determines, threshold_coin,
)
from reading_the_guarded_split_twice_at_the_numbered_prism_marker import (
    GuardedPair, propagate,
)
from receiving_colored_prism_joins_from_numbered_measurements import ReceivedJoin
from signed_gate_recovery_for_qhorn_prism_markers import QHornPair, SignedGuard


class Stream:
    def __init__(self, n):
        self.n = n
        self.reads = 0

    def __next__(self):
        self.reads += 1
        if self.reads > self.n:
            raise StopIteration
        return self.reads

    def __iter__(self):
        return self


def thresholds():
    class Bits:
        def __init__(self, start, suffix):
            self.start, self.suffix = start, suffix

        def getrandbits(self, bits):
            if self.start is not None:
                value, self.start = self.start, None
                assert 0 <= value < 1 << bits
                return value
            assert bits == 1 and self.suffix is not None
            return self.suffix

    histories = 0
    for cap in range(17):
        size = 1 << (2*(cap+1).bit_length())
        cut = {}
        for j in range(1, cap+1):
            cell, rem = divmod(size*j, j+1)
            if rem:
                assert cell not in cut
                cut[cell] = F(rem, j+1)
        for w in range(cap+1):
            hit, reads = 0, Counter()
            for cell in range(size):
                if cell in cut:
                    tests = ((0, cut[cell]), (1, 1-cut[cell]))
                else:
                    tests = ((None, 1),)
                for side, prob in tests:
                    stream = Stream(w)
                    hit += prob*threshold_coin(stream, cap, Bits(cell, side))
                    reads[stream.reads] += prob
                    histories += 1
            assert hit == size*F(w, 1+w)
            assert sum(reads.values()) == size
            for j in range(1, min(w+1, cap)+1):
                assert sum(p for k, p in reads.items() if k >= j) == size*(F(1,j)-F(1,1+cap))
            assert max(reads) <= min(w+1, cap)
    print('Uniform-prefix histories', histories)


def certificates():
    names = frozenset(range(1, 5))
    menu = [row for d in (2, 3) for row in combinations(sorted(names), d)]
    yes = trials = complete = 0
    for i in range(1 << len(menu)):
        rows = tuple(r for j, r in enumerate(menu) if i >> j & 1)
        valid = [w for w in range(16)
                 if all(sum(w >> (x-1) & 1 for x in r) == 1 for r in rows)]
        for mask in range(16):
            seeds = sorted(x for x in names if mask >> (x-1) & 1)
            if not determines(names, rows, seeds):
                continue
            yes += 1
            actual = []
            for values in product((0, 1), repeat=len(seeds)):
                res = propagate(rows, dict(zip(seeds, values, strict=True)))
                trials += 1
                if res is not None:
                    pins, rest = res
                    assert set(pins) == names and not rest
                    actual.append(sum(b << (x-1) for x, b in pins.items()))
            assert sorted(actual) == valid
            complete += len(valid)
    print('Accepted generator tests, hard pins and words', yes, trials, complete)


def instances(n, possible):
    corners = tuple(tuple((i+1)*s for i, s in enumerate(signs))
                    for signs in product((-1,1), repeat=3))
    return corners[int(possible):]+tuple((i, i+1, i+2) for i in range(2, n-1))


def skeleton(p):
    return SimpleNamespace(
        triples=tuple((i//3, (j-p.m)//3, (p.successor[j]-2*p.m)//3)
                      for i,j in enumerate(p.successor[:p.m])),
        marker=int(not p.inverted), inverted=int(p.inverted))


def hard(n, clauses, inverted=False, *, exhaustive=True, loud=False):
    job = tuple((n+1, *r) for r in clauses)
    p = (two_taps(n+1, job, 0, True)[0] if inverted else
         linear_marker(n+1, job, 0, triads=True).program)
    rec = skeleton(p)
    d = LatePair(rec)
    m = 1 << n
    assert d.mass == m
    assert all(d.accepts(d.easy, (b,)*n) for b in (0,1))
    if exhaustive:
        value = len(models(n, clauses, 0))
        # Force survival through the free half and every final pin test.
        class Survive:
            first = True

            def randrange(self, total):
                if self.first:
                    self.first = False
                    assert total == m+1
                else:
                    assert total == m+1+value
                return 0
        assert d.floor_coin(Survive()) == int(value > 0)
        assert F(m, m+1)+F(value, (m+1)*(m+1+value)) == F(m+value, m+1+value)
    else:
        value = 'unexpanded'
    if not loud:
        return
    branch = GuardedPair(rec, limit=len(rec.triples)).other
    cap = len(rec.triples).bit_length()
    if n >= 13:
        assert len(branch.branch) > cap
        try:
            GuardedPair(rec)
        except ValueError as e:
            assert 'budget' in str(e)
        else:
            raise AssertionError('earlier budget sufficed')
    if not inverted:
        assert SignedGuard(rec).n == n+1
        try:
            QHornPair(rec)
        except ValueError as e:
            assert 'outside q-Horn' in str(e)
        else:
            raise AssertionError('unexpected q-Horn orientation')
    print('Controls', n, inverted, len(rec.triples), len(branch.branch), cap,
          'free and late', m, value, flush=True)


def late():
    for n in (3, 5, 13):
        for possible in (False, True):
            hard(n, instances(n, possible), loud=True)
    for possible in (False, True):
        hard(5, instances(5, possible), True, loud=True)
    hard(20, instances(20, True), exhaustive=False, loud=True)
    # Repeated and opposite literals in the late formula are intentional.
    menu = [r for j in (1, 2) for r in product((-1, 1), repeat=j)]
    for c in menu:
        for d in menu:
            hard(1, (c, d))
    print('Repeated signed pairs', len(menu)**2)


def physical(inverted):
    # A fresh first literal 2 makes the x_1=1 constraint optional.
    p = two_taps(2, ((2, 1),), 0, inverted)[0]
    _, reader, obs, tap = carrier(p)
    reader.native.mapping, obs, tap = switch(reader.native.mapping, obs, tap)
    rec = ReceivedJoin(reader, {}, obs, tap)
    d = LatePair(rec)
    assert d.mass == 2 and d.hard_count() == 1
    marked = Counter((rec.marker in word) ^ rec.inverted for word in covers(rec.triples))
    assert marked == {0: 1, 1: 3}
    pin = [d.accepts(1-d.easy, (i,)) for i in (0, 1)]
    fail = 3+pin.index(False)
    success = 3+pin.index(True)

    class Coin:
        def __init__(self, values, orientation):
            self.values = iter(values)
            self.orientation = orientation

        def randrange(self, n):
            pos, expected = next(self.values)
            if expected:
                assert n == expected
            else:
                assert n > 10**20   # Registered proposal, force the floor arm.
            assert 0 <= pos < n
            return pos

        def getrandbits(self, width):
            assert width == 1
            return self.orientation

    for exhaustive, expected, trial in [
        (False, 0, ((fail, 5), (0, 5))),
        (False, 1, ((fail, 5), (success, 5))),
        (True, 0, ((0, 3), (1, 4))),
        (True, 1, ((0, 3), (0, 4))),
    ]:
        for orientation in (0, 1):
            rng = Coin(((0, None), *trial), orientation)
            result = d.draw(rng, exhaustive=exhaustive)
            assert next(rng.values, None) is None
            assert result == (orientation, orientation ^ expected)
    print('Late signed tape', inverted, rec.law.N, len(obs), marked, 'eight paths')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('enable assertions')
    thresholds()
    certificates()
    late()
    for polarity in (False, True):
        physical(polarity)
