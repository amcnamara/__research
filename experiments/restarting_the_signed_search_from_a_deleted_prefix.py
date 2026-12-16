"""Nested least-supported restarts, including adaptive modes.

Every proposed restart fixes the prefix it claims was the last viable
one. Only the finite checks, or the explicit direct-search control, get
to enumerate solutions. Bit order in prefixes and columns is low first.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from math import comb
from types import SimpleNamespace

from deleting_the_least_supported_sat_prefix_index import Menu, satisfies
from reading_a_forced_mask_by_searching_the_public_hash_bucket import (
    HashBody, parse, parity, public_rows, read_source, verify,
)


def price(n, count, cap):
    last = ((count-1).bit_length()+1)//cap
    return count * sum(comb(max(0, n+1-(cap-1)*j), j)
                       for j in range(last+1))


def oriented_reply(ask, mode, direction, trace, menu, sign):
    """Feed the only still viable labels to the mode, one at a time."""
    code = 0
    for h in range(menu.k):
        predicted = ask(mode, trace, menu, h, code, sign)
        if direction is None:
            direction = sign ^ predicted  # every first code starts with 0
        code |= (sign ^ predicted ^ direction) << h
    return direction, code


def nested(n, rows, count, cap, ask, sign):
    assert count >= 2 and cap >= 3
    budget = (count-1).bit_length()+2
    stats, proposed = Counter(), []

    def visit(trace, modes, room):
        initial = not trace
        x, start = (0, 0) if initial else (
            trace[-1][0].prefixes[trace[-1][1]], trace[-1][0].depth)
        r = len(modes)
        k = min(cap, room if initial else r.bit_length())
        assert r and 0 < k <= room
        stats['weight'] += r
        stats['runs'] += 1
        codes = tuple(range(2, 1 << k, 2) if initial else range(1 << k))
        m = len(codes)
        keep, claims = [x], []
        for d in range(start+1, n+1):
            keep = [w + (b << (d-1)) for w in keep for b in range(2)]
            charged = 0
            while len(keep) >= m:
                menu = Menu(d, tuple(keep[:m]), k, codes)
                supports = {a: [] for a in codes}
                for mode, orient in modes:
                    direction, code = oriented_reply(
                        ask, mode, orient, trace, menu, sign)
                    if code in supports:
                        supports[code].append((mode, direction))
                j = min(range(m), key=lambda t: len(supports[codes[t]]))
                child = tuple(supports[codes[j]])
                assert len(child)*m <= r and len(child) < 1 << (room-k)
                charged += len(child)
                stats['deletions'] += 1
                stats['calls'] += k*r
                if child:
                    assert k == cap and d-start+int(initial) >= cap
                claims.append((menu, j, child))
                keep.pop(j)
            assert charged <= r
        for w in keep:
            stats['full tests'] += 1
            if satisfies(rows, w):
                return w
        for menu, j, child in claims:
            later = trace+((menu, j),)
            if child:
                witness = visit(later, child, room-k)
                if witness is not None:
                    return witness
            else:
                proposed.append(later)
        return None

    found = visit((), tuple((i, None) for i in range(count)), budget)
    assert stats['weight'] <= price(n, count, cap)
    assert found is None or satisfies(rows, found)
    return found, proposed, stats


def ballot(mode, trace, menu, h, low, sign):
    """Use all previous real labels. Only the current column is requested."""
    if not trace:
        code = menu.codes[mode % len(menu.codes)]
    else:
        mode_index = mode // len(trace[0][0].codes)
        for earlier, _ in trace[1:]:
            mode_index >>= earlier.k
        code = mode_index ^ sum(j for _, j in trace)
    mismatch = low != code % (1 << h)
    return (mode & 1) ^ sign ^ (code >> h & 1) ^ int(mismatch)


def genuine(path, words):
    old = set(words)
    for menu, j in path:
        viable = {x for x in words if menu.valid(x)}
        if {menu.value(x) for x in viable} != {menu.codes[j]}:
            return set()
        old &= viable
    assert old
    return old


def certify(path, count, ask, sign):
    truth = set()
    for i in range(count):
        pairs = set()
        for t, (menu, j) in enumerate(path):
            a = menu.codes[j]
            for h in range(menu.k):
                label = (a >> h & 1) ^ sign
                answer = ask(i, path[:t], menu, h, a % (1 << h), sign)
                truth.add(label)
                pairs.add((label, answer))
        assert any({(0, y), (1, y)} <= pairs for y in range(2))
    assert truth == {0, 1}
    assert sum(menu.k for menu, _ in path) <= (count-1).bit_length()+2


def clauses(n, models):
    """For a small chosen set use its ternary projection closure."""
    rows = []
    for ijk in combinations(range(n), 3):
        for values in product((0, 1), repeat=3):
            if all(tuple(x >> i & 1 for i in ijk) != values for x in models):
                rows.append(tuple((-1 if bit else 1)*(i+1)
                                  for i, bit in zip(ijk, values)))
    assert set(models) == {x for x in range(1 << n) if satisfies(rows, x)}
    return tuple(rows)


def tiny():
    totals = Counter()
    for table, count, sign in product(range(256), (2, 3, 4, 7, 24), (0, 1)):
        words = {x for x in range(8) if table >> x & 1}
        rows = clauses(3, words)
        won, paths, stats = nested(3, rows, count, 3, ballot, sign)
        if won is not None:
            totals['returned'] += 1
            assert won in words
        elif not words:
            totals['empty'] += 1
        else:
            totals['missed'] += 1
            candidates = [p for p in paths if genuine(p, words)]
            assert candidates
            for path in candidates:
                certify(path, count, ballot, sign)
                totals['true candidate'] += 1
        totals['weight'] += stats['weight']
        totals['bound'] += price(3, count, 3)
    print('all truth tables', totals)


def layers():
    for n, count, x in ((7, 24, 1 << 6), (10, 192, 1 << 9),
                        (12, 1536, 1 << 11)):
        rows = clauses(n, {x})
        won, paths, stats = nested(n, rows, count, 3, ballot, 1)
        assert won is None
        valid = [p for p in paths if genuine(p, {x})]
        assert valid
        path = max(valid, key=len)
        certify(path, count, ballot, 1)
        print('layers', n, count, 'depths', [m.depth for m, _ in path],
              dict(stats), 'bound', price(n, count, 3))


FACTORS = tuple(sorted(range(1, 16), key=lambda a: (a.bit_count(), a)))


def lift(x):
    return sum(int(x & a == a) << i for i, a in enumerate(FACTORS))


def functional(f):
    table = [f(x) for x in range(16)]
    for j in (1, 2, 4, 8):
        for x in range(16):
            if x & j:
                table[x] ^= table[x ^ j]
    y = sum(table[a] << i for i, a in enumerate((0, *FACTORS)))
    assert all(parity(y & (1+2*lift(x))) == f(x) for x in range(16))
    return y


def signed(sign):
    rows = clauses(4, {4, 8})
    cnf = list(rows)
    for gate, a in enumerate(FACTORS[4:], 5):
        b = a & -a
        i, j = sorted((FACTORS.index(b)+1, FACTORS.index(a ^ b)+1))
        assert i < j < gate
        for u, v in product((0, 1), repeat=2):
            cnf.append((-i if u else i, -j if v else j, gate if u and v else -gate))
    p = HashBody(15, cnf)
    layout = SimpleNamespace(**{k: getattr(p, k) for k in
                              ('mark', 'n', 'names', 'old', 'prefix', 'D',
                               'start', 'width_bits')}, source=())
    stats = Counter()

    @lru_cache(None)
    def read(source):
        return tuple(x for x in range(1 << layout.names) if satisfies(source, x))

    @lru_cache(None)
    def public(menu, h):
        row = functional(lambda x: int(not menu.valid(x)))
        mask = functional(lambda x: menu.value(x) >> h & 1 if menu.valid(x) else 0)
        status = 4+h+3*int(menu.codes[0] == 0)
        history = p.history(1, status, [row]+[0]*(p.q-2), mask, sign)
        arms = public_rows(p, None, history)

        # Only the two actual printed arms and a blank layout reach the reader.
        _, eqs, pins, y = parse(layout, arms)
        source = tuple(sorted(read_source(layout, arms[0])))
        words = read(source)
        choices = {x: parity(y & (1+2*x)) ^ pins[-1] for x in words
                   if all(not parity(a & (1+2*x)) for a in eqs)}

        # Independent raw projection, then complete and verify both arms.
        assert set(source) == set(cnf) and tuple(eqs) == (row,)
        assert pins == history and y == mask and set(words) == {lift(4), lift(8)}
        assert choices == {lift(x): (menu.value(x) >> h & 1) ^ sign
                           for x in (4, 8) if menu.valid(x)}
        for x in words:
            for b, trial in enumerate(arms):
                ok = verify(p, pins, b, trial, p.complete(pins, b, [x]))
                assert ok == (choices.get(x) == b)
                stats['accepted' if ok else 'rejected'] += 1
        stats[('dead', 'forced', 'flexible')[len(set(choices.values()))]] += 1
        w = layout.width_bits
        stage, column = divmod(sum(pins[w+j] << j for j in range(w))-4, 3)
        return choices, pins[-1], stage, column

    def weak(i, trace, menu, h, low, s):
        _, polarity, stage, column = public(menu, h)
        assert (stage, column, polarity) == (len(trace), h, s)
        # On this two-block control no raw menu indices are needed.
        wanted = 2*(i+1) if not stage else (trace[0][0].codes[trace[0][1]] >> 2 & 1)
        return ((i & 1) ^ polarity ^ (wanted >> column & 1)
                ^ int(low != wanted % (1 << column)))

    def direct(i, trace, menu, h, low, s):
        if i == 2:
            return min(public(menu, h)[0].values(), default=1)
        return weak(i, trace, menu, h, low, s)

    x, paths, _ = nested(4, rows, 3, 3, weak, sign)
    assert x is None
    valid = [p0 for p0 in paths if genuine(p0, {4, 8})]
    assert len(valid) == 1
    path, = valid
    certify(path, 3, weak, sign)
    assert [m.depth for m, _ in path] == [2, 4]
    assert genuine(path, {4, 8}) == {8}
    first, last = (public(m, 0)[0] for m, j in path)
    assert set(first) == {lift(4), lift(8)} and set(last) == {lift(8)}
    direct_x, _, _ = nested(4, rows, 3, 3, direct, sign)
    assert direct_x in (4, 8)
    print('signed', sign, 'names', p.n, 'base', len(p.base),
          'public columns', public.cache_info().currsize, dict(stats),
          'search', direct_x, 'first', sorted(first), 'last', sorted(last))


if __name__ == '__main__':
    tiny()
    layers()
    for polarity in range(2):
        signed(polarity)
