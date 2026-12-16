"""Lists of candidate prefixes against uniform public algorithms.

A reader replies to the two trials for one bit of the list index. If the
program ever removes the last viable prefix then every index bit there is
forced. Restart on every deletion since no test locates that step.
"""

from collections import Counter
from dataclasses import dataclass
from functools import lru_cache
from itertools import product

from covering_a_public_reader_list_on_one_sat_prefix_tree import (
    bounded_search, planted, propagate, solutions,
)


def satisfies(rows, word):
    return all(any((word >> (abs(v)-1) & 1) == (v > 0) for v in row)
               for row in rows)


@dataclass(frozen=True)
class Menu:
    depth: int
    prefixes: tuple
    k: int
    codes: tuple

    def valid(self, x):
        return x % (1 << self.depth) in self.prefixes

    def value(self, x):
        return self.codes[self.prefixes.index(x % (1 << self.depth))]


def prune(n, rows, k, codes, discard):
    """Words and prefix labels are little-endian. This receives no solver."""
    keep = [0]
    removed = []
    for depth in range(1, n+1):
        keep = [w + (b << (depth-1)) for w in keep for b in range(2)]
        while len(keep) >= len(codes):
            menu = Menu(depth, tuple(keep[:len(codes)]), k, codes)
            j, child = discard(menu)
            assert 0 <= j < len(codes)
            removed.append((menu, j, child))
            keep.pop(j)
    assert len(removed) <= n * (len(codes)-1)
    return next((x for x in keep if satisfies(rows, x)), None), removed


def search(n, rows, count, cap, replies, stats):
    """Return a verified assignment or candidate labeled transcripts.

    Each proposed transcript states that the discarded index was unique
    at a sequence of pruning steps. Only the independent test harness can
    check that this statement was true on a finite YES instance.
    """
    assert count >= 2 and cap >= 3
    budget = (count-1).bit_length()+2
    candidates = []

    def visit(active, ref, path, remaining):
        stats['runs'] += 1
        initial = ref is None
        r = len(active)
        k = min(cap, budget if initial else r.bit_length())
        assert 1 <= k <= remaining
        codes = tuple(range(2, 1 << k, 2) if initial else range(1 << k))

        def discard(menu):
            predictions = replies(menu)
            mask = (1 << k)-1
            assert len(predictions) == count and all(0 <= x <= mask for x in predictions)
            # First bit of every initial code is zero. Complement the
            # predicted word if necessary. The public sign cancels.
            roots = tuple(v & 1 for v in predictions) if initial else ref
            bucket = {code: [] for code in codes}
            for i in active:
                word = predictions[i] ^ (mask * roots[i])
                if word in bucket:
                    bucket[word].append(i)
            j = min(range(len(codes)), key=lambda h: len(bucket[codes[h]]))
            left = tuple(bucket[codes[j]])
            assert len(left)*len(codes) <= r
            assert len(left) < 1 << (remaining-k)
            stats['deletions'] += 1
            stats['max stages'] = max(stats['max stages'], len(path)+1)
            return j, (left, roots)
        word, cuts = prune(n, rows, k, codes, discard)
        if word is not None:
            stats['winner depth'] = len(path)
            return word
        for menu, j, (left, roots) in cuts:
            chosen = path+((menu, j),)
            if left:
                candidate = visit(left, roots, chosen, remaining-k)
                if candidate is not None:
                    return candidate
            else:
                candidates.append(chosen)
        return None
    x = visit(tuple(range(count)), None, (), budget)
    assert stats['max stages'] <= (budget+cap-1)//cap
    assert x is None or satisfies(rows, x)
    return x, candidates


def check(n, rows, count, cap, replies, flip, *, truth=None):
    stats = Counter()
    x, candidates = search(n, rows, count, cap, replies, stats)
    if truth is None:
        truth = tuple(solutions(rows, n))
    if x is not None:
        assert x in truth
        return stats, x, ()
    stats['guesses'] = len(candidates)
    if not truth:
        return stats, None, ()

    # Enumerate the outputs of the verifier independently. No information
    # about which prefix extends was available to the search algorithm.
    found = []
    for guess in candidates:
        if not all({menu.value(x) for x in truth if menu.valid(x)} == {menu.codes[j]}
                   for menu, j in guess):
            continue
        stats['genuine'] += 1
        pairs = [set() for _ in range(count)]
        for menu, j in guess:
            for i, pred in enumerate(replies(menu)):
                for h in range(menu.k):
                    pairs[i].add((flip ^ (menu.codes[j] >> h & 1), pred >> h & 1))
        for table in pairs:
            assert any({(0, y), (1, y)} <= table for y in range(2))
        assert sum(menu.k for menu, _ in guess) <= (count-1).bit_length()+2
        found.append(guess)
    assert found
    return stats, None, max(found, key=len)


def arithmetic():
    """All possible reader distributions have this worst residual bound."""
    cases = 0
    for count, cap in product(range(2, 10001), range(3, 18)):
        budget = (count-1).bit_length()+2
        k = min(cap, budget)
        left = count//((1 << (k-1))-1)
        total = k
        while left:
            assert left < 1 << (budget-total)
            k = min(cap, left.bit_length())
            left >>= k
            total += k
        cases += 1
        assert total <= budget
    print('worst residual schedules', cases)


def one_group():
    """Every response table for two readers and the three initial codes."""
    codes = (2, 4, 6)
    comparisons = Counter()
    for replies in product(range(8), repeat=2):
        counts = [sum(x in (code, 7 ^ code) for x in replies) for code in codes]
        j = counts.index(min(counts))
        assert counts[j] == 0
        for x in replies:
            pairs = {(codes[j] >> b & 1, x >> b & 1) for b in range(3)}
            assert any({(0, v), (1, v)} <= pairs for v in (0, 1))
        comparisons[j] += 1
    print('all two-reader tables', sorted(comparisons.items()))


def dpll(n, rows, count, sign, stats, *, direct=False):
    """Branch on the public index and simplify both signed trials.

    For each allowed prefix, project deterministic index/selection gates
    and check the remaining source. The final comparison uses all clauses
    but bounded depth on old names. Optional exact enumeration on the last
    reader is a control on this small formula.
    """
    @lru_cache(None)
    def status(depth, prefix):
        units = tuple((j if prefix >> (j-1) & 1 else -j,) for j in range(1, depth+1))
        residual = propagate(units+tuple(rows))
        costs = []
        for i in range(count):
            if direct and i == count-1:
                score = 1 if next(solutions(rows, n, tuple(u[0] for u in units)),
                                  None) is not None else -1
            else:
                order = tuple(1+(t+i) % n for t in range(n))
                score = bounded_search(residual, order, 0x9E37*(1+i), 1+i % 3, stats)
            costs.append(score)
        return costs

    @lru_cache(None)
    def replies(menu):
        scores = [status(menu.depth, u) for u in menu.prefixes]
        out = [0]*count
        for h in range(menu.k):
            stats['questions'] += 1
            groups = [[s for s, c in zip(scores, menu.codes) if (c >> h & 1) ^ sign == b]
                      for b in range(2)]
            for i in range(count):
                lo, hi = (max((s[i] for s in group), default=-1) for group in groups)
                bit = int(hi > lo) if hi != lo else ((40503*(i+1) >> h & 1) ^ sign)
                out[i] |= bit << h
        return tuple(out)
    return replies


def trials():
    n, count = 29, 16
    for delayed in (False, True):
        cnf = planted(n, 0x12902498, delayed)
        truth = tuple(solutions(sorted(cnf, key=lambda c: -abs(c[0])), n))
        assert len(truth) == 2
        for direct, sign in product((False, True), range(2)):
            info = Counter()
            reply = dpll(n, cnf, count, sign, info, direct=direct)
            runs, witness, path = check(n, cnf, count, 3, reply, sign, truth=truth)
            if direct or not delayed:
                assert witness == 311436446
            else:
                assert witness is None
                assert (runs['runs'], runs['guesses'], runs['genuine']) == (43, 7243, 1)
                assert sum(m.k for m, _ in path) == 6
            print('delayed, exact, sign', delayed, direct, sign, witness, dict(runs),
                  dict(info), 'cuts', [(m.depth, m.k, j) for m, j in path])


def small():
    """Verify the whole algorithm on each possible three-name YES and NO."""
    answers = Counter()
    for good in range(256):
        cnf = [tuple((-j if x >> (j-1) & 1 else j) for j in range(1, 4))
               for x in range(8) if not good >> x & 1]
        for count, sign in product((3, 7, 16, 40), (0, 1)):
            def votes(m):
                # Arbitrary public functions of the full requested program.
                key = sum((v+1)**2 for v in m.prefixes)+13*(256-good)
                return tuple(((key*(i+7)+3*i) ^ (i >> 1) ^ -sign) % (1 << m.k)
                             for i in range(count))
            runs, x, guess = check(3, cnf, count, 3, votes, sign)
            if not good:
                answers['NO'] += 1
            elif x is None:
                answers['forced cover'] += 1
            elif runs['winner depth']:
                answers['restart success'] += 1
            else:
                answers['immediate success'] += 1
    print('all three-name truth sets', dict(answers))
    assert all(answers[case] > 0 for case in
               ('NO', 'forced cover', 'immediate success', 'restart success'))


if __name__ == '__main__':
    arithmetic()
    one_group()
    small()
    trials()
