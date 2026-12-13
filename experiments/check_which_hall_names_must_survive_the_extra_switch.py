"""Independent 19-run restriction. No top choice, level or axis is pinned.

Turn the switch off at unchanged level. How many of the local names must
one watch, in addition to the selected block, for this face to refute 18?
The answer is for this specific restriction, using exact local five-sets.
"""
import argparse
from collections import Counter
from hashlib import file_digest
from itertools import combinations, product
import os
from pathlib import Path
from subprocess import run, DEVNULL
from tempfile import TemporaryDirectory

from check_all_top_tags_and_neighbor_reports_on_the_hall_face import (
    AXIS, SINGLE, SQUARE, floor,
)
from check_the_last_two_distinct_hall_words_before_the_switch_is_lost import edges
from check_three_inversions_for_optional_joint_certificates import verify_positive_lrat


def low(x, y, z):
    """Bits name holes. Two aligned doubles give the stronger rooted floor."""
    return floor((x, y))+int(x.bit_count() == y.bit_count() == 2)+z


class Formula:
    def __init__(self, watch, exact=True):
        self.n = 1
        self.clauses = [(1,)]
        self.bits, self.rank = {}, {}

        def new():
            self.n += 1
            return self.n

        def add(*xs):
            if 1 not in xs:
                self.clauses.append(tuple(x for x in xs if x != -1))

        def below(p, k):
            if k < low(*p):
                return -1
            return 1 if k >= 16 else self.rank[p][k]

        order = sorted(AXIS, reverse=True)
        self.points = [(x, y, z) for x, y, z in product(order, order, (0, 1))
                       if not (x in SQUARE and y in SQUARE)]
        for p in self.points:
            x, y, z = p
            self.rank[p] = {k: new() for k in range(low(*p), 16)}
            for k in range(13, 15):
                add(-below(p, k), below(p, k+1))
            omit = [new() for _ in range(8)]
            second = new()
            last = new() if z else -1
            self.bits[p] = [*omit, second, last]
            if exact:
                for six in combinations(omit, 6):
                    add(*six)
            for four in combinations(omit, 4):
                add(*(-i for i in four))

            for a, b, i in ((x, y, 0), (y, x, 1)):
                escape = second if not i else -second
                for j in range(16):
                    if a >> j & 1:
                        add(last, escape, omit[j//4], omit[4+j%4])
                # A report at this level must cover all holes exposed by
                # any equal-price restriction of that axis, however distant.
                for d in order:
                    if a & ~d or a == d:
                        continue
                    k = low(d, b, z)
                    if k < low(*p):
                        continue
                    for j in range(16):
                        if (a ^ d) >> j & 1:
                            add(-below(p, k), last, escape, omit[j//4], omit[4+j%4])

        step = {x: [y for y in order if x != y and not x & ~y and not any(
            u not in (x, y) and not x & ~u and not u & ~y for u in order)]
                for x in order}
        for p in self.points:
            x, y, z = p
            children = [(x, b, z) for b in step[y]]+[(a, y, z) for a in step[x]]
            if z:
                children.append((x, y, 0))
            for q in children:
                if q not in self.rank:
                    continue
                for k in range(low(*p), 17):
                    add(-below(p, k), below(q, k))
                    for i, (u, v) in enumerate(zip(self.bits[p], self.bits[q], strict=True)):
                        if z != q[2] and i < 8 and i not in watch:
                            continue
                        if u != v:
                            add(-below(p, k), below(q, k-1), -u, v)
                            add(-below(p, k), below(q, k-1), u, -v)
        for z, t, i in product((0, 1), SQUARE, (0, 1)):
            add(*(-below((u, t, z) if i else (t, u, z), 13+z) for u in SINGLE))
        assert self.n == 49045 and len(self.points) == 4154

    def write(self, path):
        with path.open('w') as out:
            print('p cnf', self.n, len(self.clauses), file=out)
            for c in self.clauses:
                print(*c, 0, file=out)


def expand(tag, picked):
    """Restore ten actual vertex IDs. The 1x1 report has no local payload."""
    if tag == 2:
        return tuple(range(8, 18))
    base = set(range(4*tag+4, 9)) | set(range(9, 9+4*tag))
    base.update(4*tag+(i if i < 4 else i+5) for i in picked)
    return tuple(sorted(base))


def inspect(form, watch, answer):
    """Recheck all comparable pairs in both layers and across the switch."""
    true = {int(t) for line in answer.splitlines() if line.startswith('v ')
            for t in line.split()[1:] if int(t) > 0}
    assert all(any((x in true if x > 0 else -x not in true) for x in clause)
               for clause in form.clauses)
    table = {}
    for p in form.points:
        x, y, z = p
        bits = form.bits[p]
        k = min([k for k, lit in form.rank[p].items() if lit in true]+[16])
        assert low(*p) <= k <= 16
        tag = 2 if bits[-1] in true else int(bits[-2] in true)
        picked = frozenset(i for i, b in enumerate(bits[:8]) if b not in true)
        assert len(picked) == 5
        full = expand(tag, picked)
        assert len(full) == len(set(full)) == 10
        assert all(edges((65535-x, 65535-y, z), a, b) for a, b in combinations(full, 2))
        table[p] = k, full, (tag, None if tag == 2 else picked & watch)
    for z, t, i in product((0, 1), SQUARE, (0, 1)):
        assert max(table[(u, t, z) if i else (t, u, z)][0] for u in SINGLE) > 13+z
    below = {x: [y for y in AXIS if not x & ~y] for x in AXIS}
    stats = Counter()
    for (x, y, z), (k, full, seen) in table.items():
        for q in product(below[x], below[y], range(z+1)):
            if q not in table:
                continue
            j, other, label = table[q]
            across = z != q[2]
            assert j <= k
            if j == k:
                assert seen == label and (across or full == other)
            stats['comparable'] += 1
            if across and q[:2] == (x, y) and j == k and full != other:
                stats['missed'] += 1
                stats['first'] = stats.get('first', (x, y, k, full, other))
    assert stats['missed']
    return dict(stats)


def digest(path):
    with path.open('rb') as stream:
        return file_digest(stream, 'sha256').hexdigest()


def solve(mode, impossible, exact=True):
    watch = frozenset(map(int, mode))
    form = Formula(watch, exact)
    solver = os.environ.get('CADICAL', str(
        Path.home()/'.elan/toolchains/leanprover--lean4---v4.19.0/bin/cadical'))
    with TemporaryDirectory() as d:
        source, proof = Path(d)/'omitted.cnf', Path(d)/'replay.lrat'
        form.write(source)
        print('Watch', mode, 'variables, clauses, SHA', form.n, len(form.clauses), digest(source),
              flush=True)
        if impossible:
            proc = run([solver, '--plain', '--lrat', '--no-binary', source, proof], stdout=DEVNULL)
            assert proc.returncode == 20
            with proof.open() as stream:
                result = verify_positive_lrat(form.clauses, stream)
            print('Refutation, hints, proof SHA', *result, digest(proof), flush=True)
        else:
            proc = run([solver, '--plain', source], capture_output=True, text=True)
            assert proc.returncode == 10
            print('Direct ten-set control', inspect(form, watch, proc.stdout), flush=True)


NECESSARY = ('0125', '01456')
PERMITTED = ('234567', '123567', '01345', '01234')


def profile(s):
    return tuple(sum(i in s for i in group) for group in (range(3), [3], [4], range(5, 8)))


def classification():
    """Simultaneously relabel the marked rows and the off-axis columns."""
    def profiles(modes):
        return [profile(set(map(int, mode))) for mode in modes]

    def le(a, b):
        return all(u <= v for u, v in zip(a, b, strict=True))

    hist = Counter()
    for subset in range(256):
        key = profile({i for i in range(8) if subset >> i & 1})
        bad = any(le(a, key) for a in profiles(NECESSARY))
        ok = any(le(key, b) for b in profiles(PERMITTED))
        assert ok != bad
        d, _, pivot, e = key
        assert bad == (d == 3 and e >= 1 or d >= 2 and pivot == 1 and e >= 2)
        hist[bad] += 1
    assert hist == {True: 52, False: 204}
    print('Patterns ruling out a table vs permitting one', hist[True], hist[False])


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('enable assertions')
    parser = argparse.ArgumentParser()
    parser.add_argument('--full', action='store_true', help='Also refute using all bits with at most three omissions')
    args = parser.parse_args()
    classification()
    for mask in PERMITTED:
        solve(mask, False)
    for mask in NECESSARY:
        solve(mask, True)
    if args.full:
        solve('01234567', True, exact=False)
