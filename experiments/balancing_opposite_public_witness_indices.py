"""Balancing the true labels and forcing large error in both orientations.

Values are unsigned here. For a complemented physical trial, normalize
both predictions and labels by its public sign.
"""

from collections import Counter
from dataclasses import dataclass
from functools import lru_cache
from itertools import product
from math import comb
from types import SimpleNamespace

from deleting_the_least_supported_sat_prefix_index import Menu, prune, satisfies
from testing_public_index_bits_in_signed_pruning import (
    parity, parity_function, parse, public_rows, read_source,
    signed_body, solutions, verify as physical,
)


def bits(x, n):
    return tuple(x >> j & 1 for j in range(n))


def c(n, k):
    return comb(n, k) if 0 <= k <= n else 0


@lru_cache(None)
def tail(t, r, remaining, old):
    # Count suffix error patterns. Earlier answers can have been arbitrary.
    return sum(comb(remaining, k) for k in range(remaining+1)
               if old+k <= r or old+k >= t-r)


def budget(count, p, q):
    """Need correlation strictly less than p/q in absolute value."""
    assert 0 < p < q
    t = 2
    while True:
        r = t*(q-p)//(2*q)
        if count*tail(t, r, t, 0) < comb(t, t//2):
            return t, r
        t += 2


@dataclass(frozen=True)
class State:
    truth: tuple
    misses: tuple


def next_block(t, r, cap, old, stats):
    left = t-len(old.truth)
    ones = t//2-sum(old.truth)
    assert sum(tail(t, r, left, d) for d in old.misses) < c(left, ones)
    k = min(cap, left)
    good = [c(left-k, ones-y.bit_count()) for y in range(1 << k)]
    codes = tuple(y for y in range(1 << k) if good[y])
    assert sum(good) == c(left, ones)
    if len(codes) == 1:
        # Any suffix with the remaining balance is forced in full.
        assert ones in (0, left)
        k = left
        codes = ((1 << k)-1 if ones else 0,)
        assert k <= cap or c(left, ones) == 1
        stats['one continuation'] += 1
        return k, codes, None

    def choose(menu, reply):
        assert menu.codes == codes and menu.k == k
        children = []
        errors = [set() for _ in old.misses]
        new_mass = 0
        for y in range(1 << k):
            block = bits(y, k)
            err = [0]*len(old.misses)
            for j in range(k):
                vote = reply(menu, j, old.truth+block[:j])
                assert len(vote) == len(err)
                for i, v in enumerate(vote):
                    err[i] |= (v ^ block[j]) << j
            for seen, v in zip(errors, err):
                seen.add(v)
            misses = tuple(e + v.bit_count() for e, v in zip(old.misses, err))
            wrong = sum(tail(t, r, left-k, e) for e in misses)
            new_mass += wrong
            stats['prefix costs'] += 1
            if wrong < good[y]:
                children.append((codes.index(y), State(old.truth+block, misses)))
        assert all(len(seen) == 1 << k for seen in errors)
        assert new_mass == sum(tail(t, r, left, e) for e in old.misses)
        assert children
        return children[0]
    return k, codes, choose


def search(n, rows, count, p, q, cap, reply, stats):
    t, r = budget(count, p, q)
    proposals = []

    def run(old, path):
        stats['nodes'] += 1
        assert len(path) <= (t+cap-1)//cap
        if len(old.truth) == t:
            assert sum(old.truth) == t//2 and all(r < a < t-r for a in old.misses)
            proposals.append(path)
            return None
        k, codes, choose = next_block(t, r, cap, old, stats)
        if choose is None:
            menu = Menu(0, (0,), k, codes)
            label = bits(codes[0], k)
            d = list(old.misses)
            for j in range(k):
                pred = reply(menu, j, old.truth+label[:j])
                for i, v in enumerate(pred):
                    d[i] += v ^ label[j]
            return run(State(old.truth+label, tuple(d)), path+((menu, 0),))
        x, cuts = prune(n, rows, k, codes, lambda menu: choose(menu, reply))
        stats['guessed positions'] += len(cuts)
        if x is not None:
            stats['success after'] = len(path)
            return x
        for menu, j, child in cuts:
            x = run(child, path+((menu, j),))
            if x is not None:
                return x
        return None
    x = run(State((), (0,)*count), ())
    assert x is None or satisfies(rows, x)
    return x, proposals


def verify(n, rows, count, p, q, reply, witness, proposals):
    """No solution or forced-bit information enters the search."""
    truth = [w for w in range(1 << n) if satisfies(rows, w)]
    if witness is not None:
        assert witness in truth
        return []
    if not truth:
        return []
    t, _ = budget(count, p, q)
    T = t//2
    real = []
    for path in proposals:
        if not all({menu.value(w) for w in truth if menu.valid(w)} == {menu.codes[j]}
                   for menu, j in path):
            continue
        history = ()
        sums = [[0, 0] for _ in range(count)]
        for menu, j in path:
            for h, bit in enumerate(bits(menu.codes[j], menu.k)):
                for i, out in enumerate(reply(menu, h, history)):
                    sums[i][bit] += out
                history += (bit,)
        assert sum(history) == T and len(history) == t
        for a, b in sums:
            assert abs(a-b)*q < p*T
            pairs = a*b + (T-a)*(T-b)
            assert 2*q*q*pairs > (q*q-p*p)*T*T
            for last in range(2):
                offset = abs(T*a + (T+1)*b - T*last - T*T)
                assert 2*offset*q > (q-p)*T
        real.append((history, sums))
    assert real
    return real


def tiny_rows(allowed):
    return [tuple(-i if x >> (i-1) & 1 else i for i in range(1, 4))
            for x in range(8) if x not in allowed]


def voters(rule, history):
    prev = history[-1] if history else 0
    return (prev ^ (rule & 1),
            (sum(history) + (rule >> 1) + (rule >> 2)*len(history)) % 2)


def synthetic():
    statuses = Counter()
    for rule, word in product(range(8), range(8)):
        rows = tiny_rows([word])
        def reply(menu, h, history):
            return voters(rule, history)
        stats = Counter()
        x, paths = search(3, rows, 2, 1, 2, 3, reply, stats)
        real = verify(3, rows, 2, 1, 2, reply, x, paths)
        if x is None:
            print('weak covered', rule, word, real[0], dict(stats))
        statuses['covered' if x is None else 'solved'] += 1
    print('one-word cases', statuses)
    assert statuses == {'solved': 60, 'covered': 4}


def direct(sign, exact, good):
    """Evaluate the readers on the complete seven-name physical source.

    Pinned but unused affine slots expose the block, order and column, so
    the ten trials will be genuinely distinct even if a column is constant.
    Only one active row selects the requested list of prefixes.
    """
    rows = tiny_rows(good)
    body = signed_body(rows)
    blank = SimpleNamespace(**{k: getattr(body, k) for k in
                             ('mark', 'n', 'names', 'old', 'prefix', 'D',
                              'start', 'width_bits')}, source=())
    stats = Counter()
    panels = {}

    @lru_cache(None)
    def ask(menu, bit, offset):
        row = parity_function(lambda x: int(not menu.valid(x)))
        mark = parity_function(lambda x: (menu.value(x) >> bit & 1)
                               if menu.valid(x) else 0)
        slots = [row, offset, bit, menu.depth, len(menu.codes), menu.k]
        slots += [8*x+y for x, y in zip(menu.prefixes, menu.codes)]
        assert len(slots) < body.q and max(slots) < 256
        h = body.history(1, 4, slots+[0]*(body.q-1-len(slots)), mark, sign)
        arms = public_rows(body, None, h)
        _, tests, pins, marker = parse(blank, arms)
        source = read_source(blank, arms[1])
        assert tests == (row,) and pins == h and mark == marker
        assert source == set(body.source)
        assert panels.setdefault(pins, (menu, bit, offset)) == (menu, bit, offset)
        choices = set()
        for w in solutions(source, body.names):
            if any(parity(a & (1+2*w)) for a in tests):
                continue
            y = pins[-1] ^ parity(marker & (1+2*w))
            choices.add(y)
            for b, trial in enumerate(arms):
                ok = physical(body, pins, b, trial, body.complete(pins, b, [w]))
                assert ok == (y == b)
                stats['verified'] += 1
        # Check each public choice against the original three-name truth.
        assert choices == {sign ^ (menu.value(x) >> bit & 1) for x in good
                           if menu.valid(x)}
        stats[('dead', 'forced', 'flexible')[len(choices)]] += 1
        return pins[-1], min(choices, default=1)

    def answer(menu, j, history):
        polarity, solution = ask(menu, j, len(history)-j)
        earlier = tuple(y ^ polarity for y in history)
        # Raw replies use the exposed polarity and earlier signed labels.
        prev = tuple(y ^ polarity for y in earlier)
        a, b = voters(4, prev)
        raw = (a ^ polarity, solution if exact else b ^ polarity)
        return tuple(y ^ polarity for y in raw)

    x, guesses = search(3, rows, 2, 1, 2, 3, answer, stats)
    real = verify(3, rows, 2, 1, 2, answer, x, guesses)
    print('literal', sign, exact, good, x, len(panels), dict(stats),
          'proposals', len(guesses), 'real', real)
    if exact:
        assert (x in good if good else x is None)
    elif good == (4,):
        assert real == [((1, 0, 0, 1, 0, 0, 1, 1, 0, 1), [[3, 1], [2, 1]])]
        assert (len(guesses), stats['forced'], stats['dead']) == (4, 10, 9)
    elif good:
        assert x == 7 and stats['flexible'] == 2
    return x


def wrong_feedback():
    """If a reader sees the current label the permutation claim is false."""
    k = 3
    def masks(pred):
        return {tuple(x[h] ^ pred(x, h) for h in range(k))
                for x in product(range(2), repeat=k)}
    assert len(masks(lambda x, h: sum(x[:h]) % 2)) == 8
    assert len(masks(lambda x, h: x[h])) == 1


def all_causal():
    # An arbitrary binary decision tree on a three-bit block has seven
    # positions. Exhaust all pairs of response trees and all proposals.
    all_trees = []
    for tape in range(128):
        def predictions(y):
            return sum(((tape >> ((1 << j)-1+(y % (1 << j)))) & 1) << j
                       for j in range(3))
        err = [y ^ predictions(y) for y in range(8)]
        assert sorted(err) == list(range(8))
        all_trees.append(err)
    t, r = budget(2, 1, 2)
    assert (t, r) == (10, 2)
    ok = Counter()
    for first, second in product(all_trees, repeat=2):
        choices = 0
        for y, (a, b) in enumerate(zip(first, second)):
            bad = sum(tail(t, r, t-3, z.bit_count()) for z in (a, b))
            choices += bad < c(t-3, t//2-y.bit_count())
        ok[choices] += 1
    assert min(ok) >= 1
    print('causal deletion options', sorted(ok.items()))


if __name__ == '__main__':
    all_causal()
    wrong_feedback()
    synthetic()
    for sign, exact, good in product((0, 1), (False, True), ((4,), (4, 7), ())):
        direct(sign, exact, good)
