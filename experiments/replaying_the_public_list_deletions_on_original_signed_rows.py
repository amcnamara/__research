"""Replay every reached list-index question on the signed nine-name body.

For this finite verification only, each externally pinned address has
at most one unfixed source bit. The prefix predicate on the resulting
line is affine, as is every bit of its code. No extra program oracle.
"""
from collections import Counter
from functools import lru_cache
from itertools import product
from types import SimpleNamespace

import numpy as np

from keeping_the_assertion_fixed_after_a_public_answer import (
    HashBody, parse, parity, public_rows, read_source, verify, slot, rhs,
)
from restarting_the_signed_search_from_a_deleted_prefix import ballot, certify, genuine, nested, satisfies
from testing_claims_in_both_directions_of_a_public_list import tiny


def render(head, menu, h):
    # Do not even ask if the second point satisfies the exception pin.
    j, right = (head >> 1) & 3, head & 1
    if right:
        first, flip = head | 16, 5 + j % 3
    else:
        first, flip = head | 240 | (int(j != 0) << 8), None

    def extend(f):
        b = f(first)
        if flip is None:
            return b
        assert not (first >> flip & 1)
        return b | ((f(first ^ (1 << flip)) ^ b) << (flip+1))

    r = extend(lambda x: int(not menu.valid(x)))
    m = extend(lambda x: (menu.value(x) >> h) & 1 if menu.valid(x) else 0)
    return r, m


def run():
    source = tiny()
    p = HashBody(9, source)
    l = SimpleNamespace(**{k: getattr(p, k) for k in
                        ('mark', 'n', 'names', 'old', 'prefix', 'D',
                         'start', 'width_bits')}, source=())
    # Precompute only the constant tail of the pair of public prints.
    common = public_rows(p, None, (0,)*p.prefix)[0][p.mark:]
    table = {p.n+slot(p.n, c): c for c in p.base}
    assert len(table) == len(common)
    entries, offsets = [], []
    for i, a, b in common:
        c = table[i]
        assert (a, b) == rhs(c, True)
        entries.append(c)
        offsets.append((10*a+6*b) % 15)
    pos = np.abs(entries)-1
    sgn = np.where(np.asarray(entries) > 0, 1, -1).astype(np.int8)
    offset = np.asarray(offsets, dtype=np.int8)
    stats = Counter()

    @lru_cache(None)
    def read_tail(received):
        # Fixed layout is given. All old clauses come from the public rows.
        return tuple(x for x in range(512) if satisfies(received, x))

    @lru_cache(None)
    def received(hist):
        arms = tuple(tuple((i, 1+y, 1+y) for i, y in enumerate((*hist, b)))
                     + common for b in range(2))
        _, eq, pins, mask = parse(l, arms)
        cnf = tuple(sorted(read_source(l, arms[0])))
        assert pins == hist and set(cnf) == set(source) and len(eq) == 5
        w = l.width_bits
        stage, col = divmod(sum(pins[w+j] << j for j in range(w))-4, 3)
        # The direct mode uses both full signed rows and actual coordinates.
        candidates = [x for x in read_tail(cnf)
                      if all(not parity(r & (1+2*x)) for r in eq[:4])]
        true = {x: parity(mask & (1+2*x)) ^ pins[-1] for x in candidates
                if not parity(eq[4] & (1+2*x))}
        stats[("dead", "forced", "flexible")[len(set(true.values()))]] += 1
        for x, b in product(candidates, range(2)):
            full = p.complete(hist, b, [x])
            bits = np.asarray(full, dtype=np.int8)
            assert len(full) == p.n and ((bits == 0) | (bits == 1)).all()
            assert arms[b][:p.mark] == tuple((i, y+1, y+1)
                                              for i, y in enumerate(full[:p.mark]))
            # Nonpin unary slots on either Boolean value are nonzero.
            delta = ((bits[pos]-2)*sgn).sum(axis=1)
            ok = bool(np.all((offset+delta) % 15 != 0))
            assert ok == (true.get(x) == b)
            stats["checked"] += 1
            stats["passed"] += int(ok)
            if stats["checked"] <= 4:
                assert public_rows(p, None, hist) == arms
                assert verify(p, pins, b, arms[b], full) == ok
        return true, pins[-1], stage, col

    for head, shift in product(range(16), range(2)):
        if head % 8 == 1:  # empty address already tested by the parent
            continue
        rows = source + tuple((j+1 if head >> j & 1 else -j-1,) for j in range(4))
        words = {x for x in range(512) if satisfies(rows, x)}

        def history(stage, menu, h):
            eq, mask = render(head, menu, h)
            addr = [(2 << j) | (head >> j & 1) for j in range(4)]
            return p.history(5, 4+3*stage+h, addr+[eq]+[0]*(p.q-6), mask, shift)

        def policy(use_direct):
            def ask(mode, path, menu, h, low, sign):
                hist = history(len(path), menu, h)
                ans, z, stage, col = received(hist)
                assert (z, stage, col) == (sign, len(path), h)
                assert ans == {x: (menu.value(x) >> h & 1) ^ sign for x in words
                               if menu.valid(x)}
                stats["direct" if use_direct else "weak"] += 1
                if use_direct and mode == 2:
                    return min(ans.values(), default=1)
                # Implement ballot from the column and earlier labels alone.
                if not stage:
                    want = 2*(mode+1)
                else:
                    assert len(path) == 1
                    previous, index = path[0]
                    answer = previous.codes[index] ^ (7*sign)
                    want = ((answer ^ (7*z)) >> 1)-1
                result = (mode & 1) ^ z ^ (want >> col & 1) ^ int(low != want % (1 << col))
                assert result == ballot(mode, path, menu, h, low, sign)
                return result
            return ask

        weak, direct = policy(False), policy(True)
        word, traces, _ = nested(9, rows, 3, 3, weak, shift)
        if word is None:
            paths = [t for t in traces if genuine(t, words)]
            path, = paths
            assert len(path) == 2
            actual = [history(s, m, h) for s, (m, j) in enumerate(path) for h in range(m.k)]
            assert len(set(actual)) == len(actual) == 4
            certify(path, 3, weak, shift)
            printed = [received(hist)[0] for hist in actual]
            witnesses = set.intersection(*(set(t) for t in printed))
            assert witnesses == genuine(path, words)
            answers = [next(iter(t.values())) for t in printed]
            assert all(len(set(t.values())) == 1 for t in printed)
            assert answers == [shift, 1 ^ shift, shift, 1 ^ shift]
            stats["genuine"] += 1
            stats["two words"] += int(len(witnesses) == 2)
        else:
            assert word in words
            stats["weak wins"] += 1
        real, _, _ = nested(9, rows, 3, 3, direct, shift)
        assert real in words
        stats["direct wins"] += 1
    assert stats["direct wins"] == 28 and stats["genuine"] == 24
    assert stats["two words"] == 4
    print("physical", p.n, len(p.base), "tail tables", read_tail.cache_info(),
          "ordered trials", received.cache_info(), "paid", dict(stats))


if __name__ == "__main__":
    run()
