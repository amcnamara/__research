"""Crossed modular partitions. Grouping is used only in the sparse replay.

Each component is an ordinary signed SAT torus with fresh colors. The
same free variables feed the two partitions. Token names are private
to their pool. Each of their two banks can be printed first.
"""
from functools import lru_cache
from itertools import combinations, product
from random import Random

from check_the_same_integer_on_two_numbered_charge_graphs import necessary
from numbered_color_consequences_of_cubic_tables import field, Local
from shared_integer_from_numbered_cubic_tables import Space
from shared_demand_sites_in_two_cubic_charge_graphs import Demands, FrozenForest, holds
from signed_directions_in_several_numbered_field_rows import joint


@lru_cache(maxsize=8)
def module(q, count):
    p = Demands(0, spread=count-2)
    raw = [row for row, owner in zip(p.rows, p.where, strict=True) if owner and owner[0] == q]
    private = sorted({abs(x) for row in raw for x in row}-{3}-set(p.source))
    return p, raw, private


def shift_name(names, x):
    return names[x] if x > 0 else -names[-x]


def bit(z, x):
    return z[abs(x)] ^ int(x < 0)


class Cross:
    """m=0 is the 13-site, two-over-two small comparison."""

    def __init__(self, m, sign, seed, *, extra=13, broken=False):
        assert m >= 0 and m % 4 == 0 and extra in (13, 14)
        assert not broken or m == 0
        self.m, self.sign, self.broken = m, sign, broken
        self.n = n = 30*m+extra
        self.last = last = n+6
        self.start = last+1+broken
        self.extra = extra
        rng = Random(seed)
        self.header = [tuple(-(i+3) if b else i+3 for i, b in enumerate(pattern))
                       for pattern in product(range(2), repeat=3) if any(pattern)]
        self.header.extend([(-1, 2, 3), (1, -2, 3), (last if sign else -last, 3, 4)])
        self.mask = [rng.choice((1, -1))*(i+6) for i in range(n)]
        self.swaps = [rng.randrange(2) for _ in range(m//4)]
        if not m:
            self.components = {
                3: [list(range(6)), list(range(6, 13))],
                5: [[0, 1, 6, 7, 8], [2, 3, 4, 5, 9, 10, 11, 12]]}
            self.pools = []
            self.special = 1
        else:
            # For each consecutive group of four rows, shuffle the names
            # internally. Put the exceptional cells after the very last row.
            order = list(range(n))
            self.pools = []
            for a in range(0, 30*m, 120):
                b = min(n, a+120+(extra if a+120 == 30*m else 0))
                self.pools.append(tuple(range(a, b)))
                order[a:b] = rng.sample(order[a:b], b-a)
            self.special = m-1
            self.components = {
                3: [order[30*i:30*i+30] for i in range(m)],
                5: [order[30*i:30*i+15]+order[30*j+15:30*j+30]
                    for i in range(m) for j in [(i-1) % m]]}
            for groups in self.components.values():
                groups[self.special] += order[30*m:]
                assert sorted(sum(groups, [])) == list(range(n))
            self.diagonal = {order[30*i+j] for i in range(m) for j in range(15)}
            self.extras = order[30*m:]
        self.ids = tuple(range(11, 2*last-1, 2))
        self.flip = int(self.mask[0] < 0)

    def inputs(self, q, index):
        signals = [self.last+1 if self.broken and q == 5 and i == 12 else self.mask[i]
                   for i in self.components[q][index]]
        if index == self.special:
            signals += [1, self.last]
        return signals

    def modules(self):
        start = self.start
        for q in (3, 5):
            for index in range(len(self.components[q])):
                signals = self.inputs(q, index)
                p, raw, private = module(q, len(signals))
                names = dict(zip(p.source, signals, strict=True))
                names[3] = 3
                names.update((a, j+start) for j, a in enumerate(private))
                start += len(private)
                yield q, p, raw, names, private, start

    def numbered(self, mark, stats):
        """Eliminate each packet locally, then keep only raw singleton rows."""
        spaces = {q: Space(q) for q in (3, 5)}
        cost = 0
        for q, _, raw, names, _, _ in self.modules():
            printed = [tuple(shift_name(names, x) for x in row) for row in raw]
            cost += len(printed)
            local = Local(necessary(printed+self.header, mark))
            log = {}
            p = field(local, q, log)
            rows = [v for pivot, v in p.rows.items() if len(pivot) == 1]
            assert len(rows) == 1
            spaces[q].add(rows[0])
            stats.setdefault('packets', []).append(log[q])
        stats['law clauses'] = cost
        return spaces

    def controls(self, mark, x, dummy=0):
        assert len(x) == self.n
        ctrl = {1: mark, 2: mark, self.last: self.sign, 3: 0, 4: 0, 5: 0}
        if self.broken:
            ctrl[self.last+1] = dummy
        ctrl.update({abs(i): b ^ int(i < 0) for i, b in zip(self.mask, x)})
        return ctrl

    def vector(self, extras):
        chosen = self.diagonal | set(self.extras[:extras])
        return tuple(int(j in chosen) for j in range(self.n))

    def banks(self, pool, side, start, truth):
        """Stream two 60-token injections, using disjoint private OR chains."""
        off = start
        for polarity in (side, 1-side):
            choices = [self.mask[j] * (1 if polarity else -1) for j in pool]
            destinations = [i for i, name in enumerate(choices) if bit(truth, name)]
            assert len(destinations) >= 60
            banks = []
            for token in range(60):
                i = destinations[token]
                names = tuple(range(off, off+len(choices)))
                banks.append(names)
                off += len(choices)
                for j, a in enumerate(names):
                    truth[a] = int(j == i)
                x = names[0]
                for j, y in enumerate(names[1:-1], 1):
                    z = off
                    off += 1
                    truth[z] = int(i <= j)
                    yield x, y, -z
                    yield -x, z, 3
                    yield -y, z, 3
                    yield -x, -y, 3
                    x = z
                yield x, names[-1], 3
                yield -x, -names[-1], 3
                for a, name in zip(names, choices):
                    yield -a, name, 3
            for left, right in combinations(banks, 2):
                for a, b in zip(left, right):
                    yield -a, -b, 3

    def score(self, mark, x, dummy=0):
        """Backsolve the raw SAT formula and check all original clauses."""
        ctrl = self.controls(mark, x, dummy)
        assert all(holds(row, ctrl) for row in self.header)
        count = len(self.header)
        for q, p, raw, names, private, start in self.modules():
            local = {i: bit(ctrl, names[i]) for i in p.source}
            flow, error = FrozenForest(p).complete(p, q, local)
            assert error == 0
            word = dict(local)
            for v, edges in p.inc.items():
                view = p.view(q, v, local.get(p.pin.get(v), 0), (flow[e] for e in edges))
                for j, b in view.items():
                    assert word.setdefault(j, b) == b
            for j in private:
                ctrl[names[j]] = word[j]
            for row in raw:
                assert holds(tuple(shift_name(names, a) for a in row), ctrl)
            count += len(raw)
        assert len(ctrl) == start-1
        for pool, side in zip(self.pools, self.swaps, strict=True):
            for row in self.banks(pool, side, start, ctrl):
                assert len(set(map(abs, row))) == 3 and holds(row, ctrl)
                count += 1
            start += 120*(2*len(pool)-2)
        assert set(ctrl) == set(range(1, start))
        return len(ctrl), count, 2*len(ctrl)+7*count


def fast_spaces(p, mark, stats):
    """Pre-verified partition consequence for large arithmetic stress only."""
    fields = {3: Space(3), 5: Space(5)}
    for q in fields:
        for i, block in enumerate(p.components[q]):
            row = {(): (p.sign+mark)*int(i == p.special)}
            for j in block:
                u = p.mask[j]
                row[(2*abs(u)-1,)] = 1 if u > 0 else -1
                row[()] += u < 0
            fields[q].add(row)
    return fields


def checked_result(p, mark, fast=False):
    log = {}
    spaces = (fast_spaces(p, mark, log) if fast else p.numbered(mark, log))
    ids = p.ids+((2*p.last+1,) if p.broken else ())
    for q, space in spaces.items():
        assert space.signed(ids) is None and len(space.on(ids)) == (p.m or 2)
    result = joint(spaces, ids, log)
    if p.broken:
        assert result is None and log['reason'] == 'zero column'
        return None
    direction = tuple(1 if int(j < 0) == p.flip else -1 for j in p.mask)
    for q in spaces:
        assert result[q] == (direction, ((p.n+p.sign+mark) if p.flip
                                         else (-p.sign-mark)) % q)
    print('m, extras, sign, mark, rank/classes, negated, sparse row count',
          p.m, p.extra, p.sign, mark, log[3], log[5], direction.count(-1),
          log.get('law clauses', 'arithmetic'))
    return result
