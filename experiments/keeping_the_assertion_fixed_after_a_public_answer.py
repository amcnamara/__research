"""Actual public claim addresses and fresh tests of the identical proof.

The adversarial control makes false certificates possible at only one
challenge per fixed assertion. On the reached assertions the actual
direct solver produces them on exactly one edge per three-cycle.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from types import SimpleNamespace

import numpy as np

from deleting_the_least_supported_sat_prefix_index import satisfies
from restarting_the_signed_search_from_a_deleted_prefix import ballot, certify, genuine, nested
from reading_a_forced_mask_by_searching_the_public_hash_bucket import (
    HashBody, parse, parity, public_rows, read_source, verify,
)
from naming_a_multiparty_dnf_term_in_public_clause_activations import slot, rhs


def bit(a, b):
    """First member of the highest nonzero pair, and zero at the origin."""
    return int(bool(a) and a.bit_length() >= b.bit_length())


def shift(a, b):
    return b, a ^ b


def faulty(a, b):
    return bit(a, b) == bit(*shift(a, b))


def check(r, b, c, y):
    return y == bit(b, c) or (r == b ^ c and y == 1-bit(r, b))


def sizes():
    for w in (1, 2, 3, 5, 7, 10):
        N = 1 << w
        bad = Counter()
        for a in range(N):
            for b in range(N):
                assert shift(*shift(*shift(a, b))) == (a, b)
                assert check(a, b, a ^ b, 1-bit(a, b))
                if faulty(a, b):
                    bad[b] += 1
        wrong = sum(bad.values())
        assert 3*wrong == N*N+2
        assert max(bad.values()) == N//2
        print('size', N, 'false', wrong, 'max rank', max(bad.values()),
              'fraction', Fraction(wrong, N*N), 'frozen replay', Fraction(wrong, N**3))
    # All Boolean outputs on the sixteen addresses, including fixed point.
    hist = Counter()
    for word in range(1 << 16):
        errors = sum(((word >> (4*a+b)) ^ (word >> (4*b+(a ^ b)))) & 1 == 0
                     for a in range(4) for b in range(4))
        hist[errors] += 1
    assert min(hist) == 6 and hist[6] == 2*6**5
    print('all orientations', sorted(hist.items()))


def labels():
    """Names 1..6 are challenge, row and column. Name 7 is the
    complement x of the claim. The suffix has deterministic values."""
    clauses = []

    def gate(i, j, name, op):
        for u, v in product((0, 1), repeat=2):
            clauses.append((-i if u else i, -j if v else j, name if op(u, v) else -name))

    def conditional_equal(i, j):
        clauses.extend(((12, i, -j), (12, -i, j)))

    gate(1, 4, 8, lambda u, v: u and not v)
    gate(2, 8, 9, lambda u, v: u or v)  # bit(r,b)
    gate(3, 6, 10, lambda u, v: u and not v)
    gate(4, 10, 11, lambda u, v: u or v)  # bit(b,c)
    gate(7, 11, 12, lambda u, v: u ^ v)  # 1 means an honest claim
    gate(1, 3, 13, lambda u, v: u ^ v)
    gate(2, 4, 14, lambda u, v: u ^ v)
    conditional_equal(5, 13)
    conditional_equal(6, 14)
    conditional_equal(7, 9)
    return tuple(tuple(sorted(t, key=abs)) for t in clauses)


def old(r, b, c, x):
    w = r + 4*b + 16*c + 64*x
    w |= int(bool(r & 1) and not b & 2) << 7
    w |= bit(r, b) << 8
    w |= int(bool(b & 1) and not c & 2) << 9
    w |= bit(b, c) << 10
    w |= (bit(b, c) ^ x) << 11
    return w | ((r ^ b) << 12)


def controls():
    clauses = labels()
    truth = {w for w in range(1 << 14) if satisfies(clauses, w)}
    assert len(truth) == 70
    assert truth == {old(r, b, c, x)
                     for r, b, c in product(range(4), repeat=3)
                     for x in (0, 1) if check(r, b, c, 1-x)}
    print('signed addresses', len(clauses), 'assignments', len(truth))
    return clauses, truth


def fallback(clauses, truth, strict, sign):
    """Disable the solver prepass. Test the same projected predicates on
    the fourteen underlying bits, not an additional printed menu chart."""
    counted = Counter()
    for a, b in product(range(4), repeat=2):
        head = a | (b << 2) | ((a ^ b) << 4)
        pins = tuple((j+1 if head >> j & 1 else -j-1,) for j in range(6))
        rows = clauses + pins + (((12,),) if strict else ())
        words = {w for w in truth if satisfies(rows, w)}
        assert words
        returned, candidates, _ = nested(14, rows, 3, 3, ballot, sign)
        if returned is None:
            counted['miss'] += 1
            valid = [path for path in candidates if genuine(path, words)]
            assert valid
            for path in valid:
                certify(path, 3, ballot, sign)
                counted['genuine'] += 1
        else:
            assert returned in words
            counted['found'] += 1
        # A contrary bound on the first position empties this actual chart.
        dead = rows + ((1 if not head & 1 else -1,),)
        assert nested(14, dead, 3, 3, ballot, sign)[0] is None
    print('without direct prepass', strict, sign, dict(counted))


def replay_bound():
    """Compute the expected triangular minor exactly, with replacement.
    Four challenge sites per row. A row of the second test admits two
    challenges, with the other one chosen asymmetrically."""
    for extra in (False, True):
        N = 4
        R = {(a, b): {a} | ({(a+1) % N} if extra and a else set())
             for a in range(N) for b in range(N) if faulty(a, b)}
        p = Fraction(len(R), N*N)
        mu = Fraction(sum(map(len, R.values())), N**3)
        for k in range(1, 8):
            val = 0
            for b in range(N):
                for draws in product(range(N), repeat=k):
                    seen, keep = set(), []
                    for a in draws:
                        if (a, b) in R and not seen & R[a, b]:
                            keep.append(a)
                        seen.add(a)
                    assert all(u not in R[v, b] for i, u in enumerate(keep)
                               for v in keep[i+1:])
                    val += len(keep)
            exact = Fraction(val, N**(k+1))
            assert exact == sum((1-(1-Fraction(len(col), N))**k) / Fraction(len(col), N)
                                for col in R.values()) / (N*N)
            lower = k*p*p/(p+(k-1)*mu)
            assert exact >= lower
        print('sampling', extra, p, mu, 'seven draws', exact, 'lower', lower)


def signed():
    clauses, truth = controls()
    p = HashBody(14, clauses)
    layout = SimpleNamespace(**{k: getattr(p, k) for k in
                              ('mark', 'n', 'names', 'old', 'prefix', 'D',
                               'start', 'width_bits')}, source=())
    blank = (0,)*p.prefix
    template = public_rows(p, None, blank)[0][p.mark:]
    locate = {p.n+slot(p.n, c): c for c in p.base}
    assert len(locate) == len(template)
    header = []
    offsets = []
    for j, a, b in template:
        t = locate[j]
        assert rhs(t, True) == (a, b)
        header.append(t)
        offsets.append((10*a+6*b) % 15)
    terms = np.array(header)
    ix = abs(terms)-1
    coefficient = np.where(terms > 0, 1, -1).astype(np.int8)
    price = np.array(offsets, dtype=np.int8)
    book = {}
    seen = set()
    stats = Counter()
    print('body', p.n, len(p.base), 'history', p.prefix)
    for strict, sign in product((0, 1), repeat=2):
        batch, expected = [], []
        for a, b, c in product(range(4), repeat=3):
            packed = a | (b << 2) | (c << 4)
            rows = [(2 << j) | (packed >> j & 1) for j in range(6)]
            rows.append((1 << 12 | 1) if strict else 0)
            h = p.history(7, 4, rows+[0]*(p.q-1-len(rows)), 1 << 7, sign)
            assert h not in seen
            seen.add(h)
            arms = tuple(tuple((i, bit+1, bit+1) for i, bit in enumerate((*h, trial)))
                         +template for trial in range(2))
            _, eqs, pins, mask = parse(layout, arms)
            assert pins == h and tuple(eqs) == tuple(rows) and mask == 1 << 7
            if not a and not c:
                assert arms == public_rows(p, None, h)
                assert set(clauses) == read_source(layout, arms[0])
            results = {w >> 6 & 1 for w in truth
                       if all(not parity(row & (1+2*w)) for row in eqs)}
            for x in range(2):
                w = old(a, b, c, x)
                wanted = (1-x == bit(b, c)) if strict else check(a, b, c, 1-x)
                assert (x in results) == wanted
                book[strict, sign, a, b, c, x] = wanted
                for trial in range(2):
                    full = p.complete(pins, trial, [w])
                    assert full[:p.mark] == (*pins, trial) and len(full) == p.n
                    assert arms[trial][:p.mark] == tuple((i, y+1, y+1)
                                                         for i, y in enumerate(full[:p.mark]))
                    ok = wanted and trial == x ^ sign
                    if b == c == a == 0:
                        assert verify(p, pins, trial, arms[trial], full) == ok
                        stats['reference'] += 1
                    batch.append(full)
                    expected.append(ok)
        # Original signed offsets at both primes, excluding the inactive
        # triples with fixed nonzero residuals. Segment to bound storage.
        arr = np.array(batch, dtype=np.int8)
        assert ((arr == 0) | (arr == 1)).all()
        for start in range(0, len(batch), 16):
            chunk = arr[start:start+16]
            loss = (chunk[:, ix]-2)*coefficient
            ok = ((price+loss.sum(axis=2)) % 15 != 0).all(axis=1)
            assert ok.tolist() == expected[start:start+len(ok)]
        stats['full'] += len(batch)
        stats['passes'] += sum(expected)

        # This is the actual verified prepass before any nested fallback.
        H = {}
        for a, b in product(range(4), repeat=2):
            x = bit(a, b)
            c = a ^ b
            if not book[strict, sign, a, b, c, x]:
                x ^= 1
            assert book[strict, sign, a, b, c, x]
            H[a, b] = x
        records = defaultdict(dict)
        for a, b in product(range(4), repeat=2):
            c = a ^ b
            if H[a, b] != H[b, c]:
                continue
            # Hold the row, column and returned claim fixed, replacing
            # only the public challenge and recalculating deterministic gates.
            records[b][a] = {r for r in range(4)
                             if book[strict, sign, r, b, c, H[a, b]]}
            assert records[b][a] == (set(range(4)) if strict else {a})
        hits = sum(map(len, records.values()))
        trials = sum(len(hit) for by_row in records.values() for hit in by_row.values())
        assert (hits, trials) == (6, 24 if strict else 6)
        if strict:
            assert sum(H[a, b] != bit(a, b) for a, b in H) == 6
        else:
            assert all(H[a, b] == bit(a, b) for a, b in H)
        print('extra pin', strict, 'sign', sign, 'false', hits, 'replays', trials,
              'false per row', [len(records[b]) for b in range(4)])
        fallback(clauses, truth, strict, sign)
    print('raw', dict(stats), 'distinct histories', len(seen))


if __name__ == '__main__':
    sizes()
    replay_bound()
    signed()
