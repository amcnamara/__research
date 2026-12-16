"""Finite controls for reading two time blocks of the actual computation.

A page is a tuple in this harness. Its local checker can ask for only a
bounded number of entries per candidate defect. The harness enumerates
the choices of indices a lower input would guess. There is no assumption
of constant time for externally computing an arbitrary page.
"""

from collections import Counter
from dataclasses import dataclass, replace
from itertools import combinations, product
from random import Random

from check_persistence_from_compact_clock_records import Machine, certify


@dataclass(frozen=True)
class Page:
    start: int
    rows: tuple
    lo: int
    hi: int

    def times(self):
        return range(self.start, self.start + len(self.rows))

    def at(self, t):
        assert t in self.times()
        return self.rows[t - self.start]


def pages(rows, ends):
    start = 0
    for end in ends:
        vals = [r.head for r in rows[start:end]]
        yield Page(start, tuple(rows[start:end]), min(vals), max(vals))
        start = end
    assert start == len(rows)


def intersect(bands):
    """Sweep the cell bands. -1 denotes a clean initial-tape range.

    For clarity this small control scans a list rather than using the
    ordered map from the proof. There is no tape history in the map.
    """
    start, end = min(a for a, _ in bands), max(b for _, b in bands)
    older = [(start, end, -1)]
    for i, (low, high) in enumerate(bands):
        assert low <= high
        new = []
        selected = []
        for lo, hi, src in older:
            if hi < low or high < lo:
                new.append((lo, hi, src))
                continue
            selected.append((max(lo, low), min(hi, high), src))
            if lo < low:
                new.append((lo, low - 1, src))
            if hi > high:
                new.append((high + 1, hi, src))
        assert len(selected) + len(new) <= len(older) + 2
        older = sorted(new + [(low, high, i)])
        yield selected


def control(M, here, last):
    for t in here.times():
        row = here.at(t)
        if not here.lo <= row.head <= here.hi:
            return False
        if not (0 <= row.state < M.stop + 2 and row.read in range(3)):
            return False
        if t == 0:
            state, head = 0, 0
        else:
            before = (here if t > here.start else last).at(t - 1)
            state, _, move = M.move(before)
            head = before.head + move
        if (state, head) != (row.state, row.head):
            return False
    return True


def agrees(M, current, earlier, band, prev=True):
    """One two-page question. The no-pointer variant expands its quantifiers."""
    lo, hi = band
    hit = lambda page, t, j: page.at(t).head == j
    for t in current.times():
        row = current.at(t)
        j = row.head
        if not lo <= j <= hi:
            continue

        if prev:
            u = row.prev
            if not -1 <= u < t:
                return False
            # One intervening time witnesses a wrong pointer.
            if any(hit(current, v, j) for v in range(max(u+1, current.start), t)):
                return False
            if u >= current.start:
                source = current
            elif earlier is None:
                if u != -1 or row.read != M.initial(j):
                    return False
                continue
            else:
                source = earlier
                if u not in source.times():
                    return False
                if any(hit(source, v, j) for v in range(u+1, source.times().stop)):
                    return False
            if not hit(source, u, j) or M.move(source.at(u))[1] != row.read:
                return False
        else:
            # In this variant the interval must be tight, as enforced below.
            trials = [(current, v) for v in range(current.start, t)]
            if earlier is not None:
                trials = [(earlier, v) for v in earlier.times()] + trials
            trials = [(page, v) for page, v in trials if hit(page, v, j)]
            val = M.initial(j) if not trials else M.move(trials[-1][0].at(trials[-1][1]))[1]
            if val != row.read:
                return False
    return True


def replay(M, collection, prev=True):
    schedule = intersect([(p.lo, p.hi) for p in collection])
    last = None
    cost = 0
    for p, cuts in zip(collection, schedule, strict=True):
        if not control(M, p, last):
            return None
        if not prev:
            # A cheap way of guaranteeing the source interval has no holes.
            if any(all(r.head != end for r in p.rows) for end in (p.lo, p.hi)):
                return None
        for lo, hi, i in cuts:
            cost += 1
            if not agrees(M, p, collection[i] if i != -1 else None, (lo, hi), prev):
                return None
        last = p
    assert cost <= 3*len(collection)-2
    return M.move(last.rows[-1])[0] == M.stop+1


def map_test():
    count, sharp = 0, 0
    intervals = tuple((a, b) for a in range(4) for b in range(a, 4))
    for d in range(1, 6):
        for series in product(intervals, repeat=d):
            cells = [-1]*4
            count += 1
            runs = 0
            for i, (band, cuts) in enumerate(zip(series, intersect(series), strict=True)):
                low, high = band
                pointed = [(x, src) for a, b, src in cuts for x in range(a, b+1)]
                assert pointed == [(x, cells[x]) for x in range(low, high+1)]
                cells[low:high+1] = [i]*(high-low+1)
                runs += len(cuts)
            assert runs <= 3*d-2
            sharp += runs == 3*d-2
    for d in range(1, 65):
        # Every band can start and finish at the center. The last one
        # revisits all positions including the remaining initial cells.
        series = [(-j, j) for j in range(d-1, 0, -1)] + [(-d, d)]
        counts = list(map(len, intersect(series)))
        assert sum(counts) == 3*d-2 and counts[-1] == 2*d-1
        if d == 64:
            print("nested blocks", d, "last", counts[-1], "total", sum(counts))
    print("early-map sweeps", count, "sharp", sharp)


def engine_test():
    rng = Random(1475049)
    stats = Counter()
    for trial in range(18):
        horizon = 8
        table = tuple(tuple((rng.randrange(6 if k else 4), rng.randrange(3),
                             rng.choice((-1, 0, 1))) for _ in range(3)) for k in range(4))
        M = Machine("010", table, 4)
        rows, outcome = M.execute(horizon)
        assert certify(M, rows) == outcome
        for mask in range(1 << (horizon-1)):
            ends = tuple(i for i in range(1, horizon) if mask >> (i-1) & 1) + (horizon,)
            ps = list(pages(rows, ends))
            for prev in (False, True):
                assert replay(M, ps, prev) == outcome
                stats["yes" if outcome else "no"] += 1
            if trial >= 6:
                continue
            for i, p in enumerate(ps):
                # Every head is rechecked even if its claimed range is too small.
                if p.lo < p.hi:
                    for narrow in (replace(p, lo=p.lo+1), replace(p, hi=p.hi-1)):
                        assert replay(M, ps[:i]+[narrow]+ps[i+1:]) is None
                        stats["narrow"] += 1
                for t in p.times():
                    row = rows[t]
                    for key, vals in (("read", range(3)), ("head", (-1, 0, 1)),
                                      ("state", range(6)), ("prev", range(-1, t))):
                        for value in vals:
                            if value == getattr(row, key):
                                continue
                            new = replace(row, **{key: value})
                            r = t-p.start
                            edit = replace(p, rows=p.rows[:r]+(new,)+p.rows[r+1:])
                            corrupted = ps[:i]+[edit]+ps[i+1:]
                            assert replay(M, corrupted) is None
                            if key != "prev":
                                assert replay(M, corrupted, False) is None
                            stats[key] += 1
    print("one-tape replays and faults", dict(stats))


def middle_write():
    # Site zero, consecutive writes 1 and 0, then accept just on reading 1.
    M = Machine("0", (((1, 1, 0),)*3, ((2, 0, 0),)*3,
                      ((3, 0, 0), (4, 0, 0), (3, 0, 0))), 3)
    rows, answer = M.execute(3)
    assert not answer
    stale = rows[:2] + [replace(rows[2], prev=0, read=1)]
    bad = list(pages(stale, (1, 2, 3)))
    assert control(M, bad[-1], bad[1]) and M.move(bad[2].rows[0])[0] == M.stop+1
    # Testing only that some prior block wrote this value would be unsound.
    assert all(agrees(M, bad[i], None if i == 0 else bad[0], (0, 0)) for i in range(3))
    for cuts in ((1, 2, 3), (2, 3), (1, 3), (3,)):
        for pointers in (True, False):
            assert replay(M, list(pages(rows, cuts)), pointers) == answer
            assert replay(M, list(pages(stale, cuts)), pointers) is None
    # Jumping over a cell can make the interval selection incomplete.
    # On such a tape the later source band [0,2] did not visit 1.
    jumps = [(1, 1), (0, 2), (1, 1)]
    assert list(intersect(jumps))[-1] == [(1, 1, 1)]
    print("stale edit changes final 0 to 1, all eight checks reject it")


def patch_test():
    stats = Counter()
    for n in range(1, 13):
        for e in range(n+1):
            for bad in combinations(range(n), e):
                for w in (1, 2, 4):
                    ends = [bad[i] for i in range(w, e, w)]+[n]
                    assert len(ends) <= 1 + e // w
                    assert all(sum(lo <= t < hi for t in bad) <= w
                               for lo, hi in zip([0]+ends, ends))
                    stats["batchings"] += 1
    # Exponent test, s=m^alpha and e=m^beta. Ignore logs only with a strict gap.
    for C in (8, 13, 16, 24, 40, 80):
        # alpha=1/(2C), beta=1/2. The all-at-once description
        # has more bits than the single safe call can take.
        assert C + (C-1) < 2*C  # 2C times (beta + (C-1)*alpha) < 2C
        assert 2 < C
        for l in range(4096, 65537, 4096):
            h = (l-3*l.bit_length())//C
            size = 1 << (h//(2*C))
            edits = 1 << (h//2)
            m = 1 << h
            if h > 4*C:
                assert size**C + edits*size**(C-1) < m
                assert edits**C > m
                stats["scales"] += 1
    print("patch budgets", dict(stats))


if __name__ == "__main__":
    map_test()
    engine_test()
    middle_write()
    patch_test()
