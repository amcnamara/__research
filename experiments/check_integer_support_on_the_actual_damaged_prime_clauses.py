"""Recover the signed clauses and audit the local LP and supported integer witnesses."""
from collections import Counter, defaultdict
from itertools import product, combinations
from check_public_pairs_when_integer_weights_extend_every_local_record import pair


def literals(rows):
    # Detect the padding by the repeated unordered triple.
    ids = Counter(tuple(sorted(map(abs, row))) for row in rows)
    (pad,) = (k for k in ids if ids[k] > 1)
    assert ids[pad] == 7
    padset = set(pad)
    constants = [s for s in rows if set(map(abs, s)) == padset]
    fixed, = (dict(zip(pad, t)) for t in product((0, 1), repeat=3)
              if all(any(t[pad.index(abs(x))] == (x > 0) for x in row) for row in constants))
    cells = defaultdict(set)
    for row in rows:
        hit = [x for x in row if abs(x) in fixed]
        if len(hit) == 1:
            a, b = (-x for x in row if x != hit[0])
            assert (hit[0] > 0) != fixed[abs(hit[0])]
            cells[a].update((a, b))
            cells[b].update((a, b))
    groups = sorted(set(tuple(sorted(g)) for g in cells.values()))
    site = {abs(a): i for i, g in enumerate(groups) for a in g}
    assert len(site) == len(cells) and all(len(g) == 11 for g in groups)
    local = defaultdict(list)
    denied = defaultdict(set)
    for row in rows:
        s = {site[abs(x)] for x in row if abs(x) in site}
        if len(s) == 1:
            local[next(iter(s))].append(row)
        elif len(s) == 3:
            key = tuple(sorted(s))
            point = tuple(sorted((-x for x in row), key=lambda a: site[abs(a)]))
            assert all(a in cells for a in point)
            denied[key].add(point)
        else:
            assert row in constants
    assert len(rows) == 300329 and len(denied) == 242 and sum(map(len, denied.values())) == 292578
    return fixed, groups, local, denied


def pattern(row, word):
    out = sum((word[abs(x)] == (x > 0)) << k for k, x in enumerate(row))
    assert out
    return out


def completions(fixed, g, rows):
    private = sorted(set(abs(x) for r in rows for x in r)-set(fixed)-set(map(abs, g)))
    assert len(private) == len(g)-3
    sols = {}
    chain = [row for row in rows if not any(abs(x) in fixed for x in row)]
    for a in g:
        hit = {abs(x): int((x == a) == (x > 0)) for x in g}
        choices = ({**fixed, **hit, **dict(zip(private, t))}
                   for t in product((0, 1), repeat=len(private)))
        sols[a], = (w for w in choices if all(any(w[abs(x)] == (x > 0) for x in row) for row in chain))
    assert all(len({pattern(row, w) for w in sols.values()}) == 3 for row in rows)
    return sols


def margins(weights):
    b = Counter()
    for point, n in weights.items():
        for x in point:
            b[x] += n
    return {x: c for x, c in b.items() if c}


class Square:
    def __init__(self, groups, key, denied):
        g, h, k = [groups[i] for i in key]
        p = len(g)
        full = set(product(g, h, k))-denied
        freq = Counter(x for w in full for x in w)
        self.extra = extra = tuple(next(x for x in a if freq[x] == p+1) for a in (g, h, k))
        self.base = base = full-{extra}
        assert len(base) == p*p and all(len({(r[i], r[j])
                                             for r in base}) == p*p for i, j in combinations(range(3), 2))
        self.f = {(x, y): z for x, y, z in base}
        u, v, w = extra
        a, = (x for x in g if self.f[x, v] == w)
        self.alt = alt = {self.f[u, y]: (a, y, self.f[a, y]) for y in h}
        self.drop = (a, v, w)
        self.low = low = dict.fromkeys(base, p)
        low[extra] = p
        low[self.drop] -= p
        for y in h:
            low[a, y, self.f[a, y]] += 1
            low[u, y, self.f[u, y]] -= 1
        assert min(low.values()) == 1 and margins(low) == dict.fromkeys(g+h+k, p*p)
        # The row permutation must reach every final letter.
        start = w
        for i in range(1, p+1):
            start = alt[start][-1]
            assert (start == w) == (i == p)

    def prescribe(self, point):
        x, y, goal = point
        z = self.f[x, y]
        weights = Counter({(x, y, z): 1})
        u = self.extra[0]
        while z != goal:
            a, t, new = self.alt[z]
            weights[self.extra] += 1
            weights[self.drop] -= 1
            weights[a, t, new] += 1
            weights[u, t, z] -= 1
            z = new
        assert weights.keys() <= self.low.keys()
        assert margins(weights) == dict.fromkeys(point, 1)
        return weights


def disjoint_hits(den, mass, target):
    """LP and signed weights supported on no hits or one hit."""
    lp = [den-sum(mass), *mass]
    ip = [1-sum(target), *target]
    assert min(lp) >= 0 and sum(ip) == 1 and sum(lp) == den
    assert all(v or not w for v, w in zip(lp, ip))
    return ip[0]


def gap_test(group, local, fixed):
    words = completions(fixed, group, local)
    at_most = [row for row in local if any(abs(x) in fixed for x in row)]
    chain = [row for row in local if row not in at_most]
    assert {tuple(sorted(-x for x in row if abs(x) not in fixed))
            for row in at_most} == set(combinations(group, 2))
    assert len(chain) == 9 and len(at_most) == 55
    mask = {row: {pattern(row, w) for w in words.values()} for row in local}
    assert all(mask[row] == {1, 2, 4} for row in chain)
    private = set(next(iter(words.values())))-set(fixed)-set(map(abs, group))
    assert all({w[x] for w in words.values()} == {0, 1} for x in private)
    assert all(sum(x in row for row in chain) == 1 for x in group)
    hits = 0
    for gap in chain:
        wires = [x for x in gap if abs(x) in private]
        assert len(wires) in (1, 2)
        if len(wires) != 2:
            continue
        letter, = (x for x in gap if x not in wires)
        # The only extra raw truth pattern has both wire literals true.
        ghost = 7 ^ (1 << gap.index(letter))
        assert ghost not in mask[gap]
        a, b = ([x for x, w in words.items() if w[abs(t)] == (t > 0)] for t in wires)
        assert sorted(a+b+[letter]) == list(group) and min(len(a), len(b)) >= 2
        split = []
        for x, y in product(a, b):
            # On wires combine the two halves relative to the center.
            # The center letter itself stays false.
            w = {k: words[letter][k] ^ words[x][k] ^ words[y][k] for k in words[x]}
            w[abs(letter)] = int(letter < 0)
            assert [z for z in group if w[abs(z)] == (z > 0)] == sorted([x, y])
            assert pattern(gap, w) == ghost and all(
                pattern(row, w) in mask[row] for row in chain if row != gap)
            split.append(w)
        den = len(split)
        masses = {k: sum(w[k] for w in split) for k in split[0]}
        cost = Counter()
        for row in at_most:
            x, y = (-x for x in row if abs(x) not in fixed)
            amount = [masses[abs(t)] if t > 0 else den-masses[abs(t)] for t in (x, y)]
            pick = [int(split[0][abs(t)] == (t > 0)) for t in (x, y)]
            cost[disjoint_hits(den, amount, pick)] += 1
        assert cost[-1] == 1
        if -2001 in group and not hits:
            print('helper pin', gap, ghost, len(a), len(b), a[0], b[0], cost)
        hits += 1
    assert hits == 7
    # Every additional disjunction pattern would pin a positive indicator,
    # forcing all other indicators to zero. Check the forced propagation.
    for letter, w in words.items():
        trial = {abs(x): int((x == letter) == (x > 0)) for x in group}
        pending = chain.copy()
        while pending:
            old = len(pending)
            for row in pending.copy():
                if any(abs(x) in trial and trial[abs(x)] == (x > 0) for x in row):
                    pending.remove(row)
                    continue
                unseen = [x for x in row if abs(x) not in trial]
                assert unseen
                if len(unseen) == 1:
                    trial[abs(unseen[0])] = int(unseen[0] > 0)
                    pending.remove(row)
            assert len(pending) < old
        assert {**fixed, **trial} == w
    return hits


def raw_audit(fixed, groups, local):
    # At each gap the largest cross probability in that group is 1/2.
    # Test every active scale and deterministic choice in all three roles.
    for width in [0, *range(2, 9), 11]:
        den = 11*max(1, width)
        for i in range(3):
            m = [den//11]*3
            m[i] = den//width if width else 0
            for point in product((0, 1), repeat=3):
                if not width and point[i]:
                    continue
                disjoint_hits(den, m, point)
    extra = sum(gap_test(g, local[i], fixed) for i, g in enumerate(groups))
    print('extra helper pins tested, raw supported per sign',
          extra, 7+extra+3*sum(map(len, local.values()))+7*292578)
    assert extra == 847


def cross_codes(square, denied):
    # Bitset index over all real records and the extra. The chosen point is never forbidden.
    cover = defaultdict(int)
    for i, row in enumerate(square.low):
        for x in row:
            cover[x] |= 1 << i
    for d in denied:
        a, b, c = (cover[x] for x in d)
        assert a & b & c == 0 and min(a & b, b & c, a & c)
        assert min(a & ~(b | c), b & ~(a | c), c & ~(a | b))
        assert (a | b | c).bit_count() < len(square.low)
    # Even a prescribed forbidden triple can have signed point marginals,
    # yet the forbidden tuple itself has no pin or nonzero coefficient.
    absent = min(denied)
    assert absent not in square.prescribe(absent) and absent not in square.low


def pins(groups, tables):
    # Leaf elimination in the conditional binary factors. Every possible assignment
    # at an untouched scope has separately been lifted, even the forbidden ones.
    lines = Counter()
    families = {s: sorted(t.low) for s, t in tables.items()}
    families.update({(i,): [(a,) for a in g] for i, g in enumerate(groups)})
    for key, family in families.items():
        residual = {s: tuple(i for i in s if i not in key)
                    for s in tables if s != key and set(s).intersection(key)}
        plan = []
        while residual:
            deg = Counter(x for ends in residual.values() for x in ends)
            v = next(i for i in deg if deg[i] == 1)
            s, = (s for s in residual if v in residual[s])
            other, = (i for i in residual.pop(s) if i != v)
            anchor, = (i for i in s if i in key)
            real = tables[s].base
            lookup = {(r[s.index(anchor)], r[s.index(other)]): r[s.index(v)] for r in real}
            # A permutation at every pin supplies uniform conditionals of weight 1/p.
            for a in groups[anchor]:
                assert {lookup[a, b] for b in groups[other]} == set(groups[v])
            plan.append((s, v, anchor, other, lookup))
        for pin in family:
            choice = [g[0] for g in groups]
            for i, a in zip(key, pin):
                choice[i] = a
            if len(key) == 3:
                assert tuple(choice[i] for i in key) in tables[key].low
            for s, v, anchor, other, lookup in reversed(plan):
                choice[v] = lookup[choice[anchor], choice[other]]
                assert tuple(choice[i] for i in s) in tables[s].base
            lines[len(key), len(plan)] += 1
    return lines


def grids(tables):
    # Join two different partitions of a nine-set, using the real 122-row relations.
    around = defaultdict(list)
    for k in tables:
        for x in k:
            around[x].append(k)
    for s in sorted(tables):
        for cols in product(*(around[i] for i in s)):
            if min(cols) <= s:
                continue
            rem = set().union(*cols)
            if len(rem) != 9:
                continue
            rem -= set(s)
            for t in around[min(rem)]:
                if not set(t) <= rem or t <= s:
                    continue
                u = tuple(sorted(rem-set(t)))
                if u not in tables or u <= s:
                    continue
                assert all(len(set(a) & set(c)) == 1 for a in [s, t, u] for c in cols)
                yield (s, t, u), cols


def join(tables, rows, cols):
    # Select the first two rows, then intersect the admissible last-row masks.
    s, t, u = rows
    masks = defaultdict(int)
    for i, word in enumerate(tables[u].low):
        for x in word:
            masks[x] |= 1 << i
    pipes = []
    for c in cols:
        x, y, z = (next(a for a in c if a in r) for r in rows)
        d = defaultdict(int)
        for r in tables[c].low:
            d[r[c.index(x)], r[c.index(y)]] |= masks[r[c.index(z)]]
        pipes.append((s.index(x), t.index(y), d))
    (i, j, a), (k, l, b), (m, n, c) = pipes
    return sum((a[r[i], q[j]] & b[r[k], q[l]] & c[r[m], q[n]]).bit_count()
               for r in tables[s].low for q in tables[t].low)


def audit(rows):
    fixed, groups, local, denied = literals(rows)
    print('parsed', len(rows), len(groups), len(denied), fixed)
    tables = {s: Square(groups, s, r) for s, r in denied.items()}
    counts = Counter()
    for s, t in tables.items():
        cross_codes(t, denied[s])
        for word in product(*(groups[i] for i in s)):
            w = t.prescribe(word)
            counts[w[t.extra]] += 1
    print('prescriptions', counts)
    assert counts == dict.fromkeys(range(11), 29282)
    histogram = pins(groups, tables)
    assert histogram == {(1, 6): 1331, (3, 15): 29524}
    print('pin totals', histogram)
    print('record and a forbidden choice', min(tables),
          tables[min(tables)].extra, min(denied[min(tables)]))
    raw_audit(fixed, groups, local)
    stats = Counter(join(tables, r, c) for r, c in grids(tables))
    print('grid join counts', stats)
    return stats


if __name__ == '__main__':
    yes, no, _ = pair(11, 5251)
    assert audit(yes) == {14645: 83, 14656: 27, 14667: 8, 14643: 3}
    assert audit(no) == {14645: 81, 14656: 27, 14667: 8, 1: 3, 0: 1, 12: 1}
