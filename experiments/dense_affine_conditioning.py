"""Exact separation, density, and affine-flat checks on original Boolean variables."""

from dataclasses import dataclass
from fractions import Fraction
from math import comb
from random import Random


def parity(word):
    return word.bit_count() % 2


@dataclass(frozen=True)
class Chart:
    offset: int
    directions: tuple

    def pin(self, form, value):
        flip = parity(form & self.offset) ^ value
        pivot = next((v for v in self.directions if parity(form & v)), None)
        if pivot is None:
            return None if flip else self
        others = tuple(v ^ pivot if parity(form & v) else v for v in self.directions if v != pivot)
        return Chart(self.offset ^ pivot if flip else self.offset, others)

    def points(self):
        points = [self.offset]
        for v in self.directions:
            points += [x ^ v for x in points]
        return frozenset(points)


def full(n):
    return Chart(0, tuple(1 << i for i in range(n)))


def outcome(chart, event):
    bad = chart
    pivots = []
    for form, value in event:
        child = bad.pin(form, value)
        if child is None:
            return None, []
        if len(child.directions) < len(bad.directions):
            pivots.append((form, value))
        bad = child
    forms = [(0, 0)]
    for form, value in pivots:
        forms += [(f ^ form, v ^ value) for f, v in forms]
    return bad, [chart.pin(form, value ^ 1) for form, value in forms[1:]]


def search(chart, events, depth, allowance=0):
    """Depth charges a chosen positive-rank event once, including a bad slice."""
    for i, event in enumerate(events):
        bad, children = outcome(chart, event)
        if bad is None:
            continue
        rest = events[i+1:]
        if not children:
            return search(chart, rest, depth, allowance-1) if allowance else None
        if depth == 0:
            return None
        branches = [(h, allowance) for h in children]
        if allowance:
            branches.append((bad, allowance-1))
        for h, budget in branches:
            answer = search(h, rest, depth-1, budget)
            if answer is not None:
                return answer
        return None
    return chart


def fails(x, event):
    return all(parity(x & form) == val for form, val in event)


def lower_tail(j, s, t):
    return sum(comb(j, i)*s**i*(1-s)**(j-i) for i in range(min(j, t)+1))


def all_flats(n):
    """Independent exhaustive affine closure, by adjoining points to singletons."""
    layer = {frozenset((x,)) for x in range(1 << n)}
    result = set()
    while layer:
        result.update(layer)
        following = set()
        for flat in layer:
            base = min(flat)
            for x in range(1 << n):
                if x not in flat:
                    following.add(flat | {y ^ x ^ base for y in flat})
        layer = following
    return result


def finite_controls():
    rng = Random(9721)
    flats = all_flats(4)
    incidence = exact = robust = 0
    for trial in range(80):
        chart = full(4)
        if trial % 3:
            chart = chart.pin(rng.randrange(1, 16), rng.randrange(2))
        xs = chart.points()
        events = [tuple((rng.randrange(1, 16), rng.randrange(2)) for _ in range(rng.randrange(1, 4)))
                  for _ in range(rng.randrange(2, 8))]
        k = max(map(len, events))
        signature = {x: tuple(i for i, e in enumerate(events) if fails(x, e)) for x in xs}
        passing = {x for x in xs if not signature[x]}
        d = len(chart.directions)
        for event in events:
            bad, children = outcome(chart, event)
            forbidden = {x for x in xs if fails(x, event)}
            assert (bad.points() if bad else set()) == forbidden
            if children:
                reach = [c.points() for c in children]
                for x in xs:
                    assert sum(x in pts for pts in reach) == (0 if x in forbidden else (1+len(reach))//2)
                for t in range(3):
                    good = {x for x in xs if len(signature[x]) <= t}
                    a = sum(Fraction(len(s & good), len(s)) for s in reach)/len(reach)
                    b = Fraction(len(good & forbidden), len(forbidden))
                    s = Fraction(len(forbidden), len(xs))
                    assert (1-s)*a+s*b == Fraction(len(good), len(xs))
                    incidence += 1
        if passing:
            best_volume = max(len(f) for f in flats if f <= passing)
            codim = d - (best_volume.bit_length()-1)
            leaf = search(chart, events, codim)
            assert leaf and len(leaf.points()) == best_volume and leaf.points() <= passing
            assert codim == 0 or search(chart, events, codim-1) is None
            p = Fraction(len(passing), len(xs))
            assert Fraction(1, 2**codim) <= p <= (1-Fraction(1, 2**k))**codim
            exact += 1
        else:
            assert search(chart, events, d) is None
        s = Fraction(1, 2**k)
        beta = Fraction(1, 2)
        A = (1-s*beta)/(1-s)
        for t in (1, 2):
            p = Fraction(sum(len(v) <= t for v in signature.values()), len(xs))
            if not p:
                continue
            g = 0
            while p*beta**t*A**(g+1) <= 1:
                g += 1
            leaf = search(chart, events, min(d, t+g), t)
            assert leaf and len({signature[x] for x in leaf.points()}) == 1
            assert len(signature[leaf.offset]) <= t and d-len(leaf.directions) <= k*t+g
            best_depth = next(i for i in range(d+1) if search(chart, events, i, t))
            assert p <= lower_tail(best_depth, s, t)
            tightened = search(chart, events, best_depth, t)
            assert d-len(tightened.directions) <= best_depth+(k-1)*t
            robust += 1
    return len(flats), exact, robust, incidence


def sharp_controls():
    for k, m in ((1, 3), (2, 3), (3, 2)):
        n = k*m
        events = [tuple((1 << (k*j+i), 0) for i in range(k)) for j in range(m)]
        xs = full(n).points()
        passing = {x for x in xs if all(not fails(x, e) for e in events)}
        assert Fraction(len(passing), len(xs)) == (1-Fraction(1, 2**k))**m
        assert search(full(n), events, m-1) is None
        assert len(search(full(n), events, m).points()) == 2**(n-m)
        s = Fraction(1, 2**k)
        for t in range(m):
            passing = {x for x in xs if sum(fails(x, e) for e in events) <= t}
            assert Fraction(len(passing), len(xs)) == lower_tail(m, s, t) > lower_tail(m+1, s, t)
            assert search(full(n), events, m-1, t) is None
    # All failure signatures on this flat are constant, and the naive three
    # literal description of NAE is compressed into two parity equations.
    nae = ((0b011, 0), (0b110, 0))
    bad, children = outcome(full(3), nae)
    assert bad.points() == {0, 7} and len(children) == 3
    for x in range(8):
        assert sum(x in c.points() for c in children) == (0 if x in (0, 7) else 2)
    for t in (1, 2):
        n = 2*t
        low = {x for x in range(1 << n) if x.bit_count() <= t}
        assert 2*len(low) >= 2**n and max(len(f) for f in all_flats(n) if f <= low) == 2**t


if __name__ == "__main__":
    nflat, nexact, nrobust, nidentity = finite_controls()
    sharp_controls()
    print(f"{nflat} four-bit affine flats, {nexact} nonempty minimum-flat instances, "
          f"{nrobust} low-loss constructions and {nidentity} exact conditional identities.")
    print("Disjoint width-1/2/3 bounds, rank-two NAE, and the half-cube low-loss obstruction passed.")
