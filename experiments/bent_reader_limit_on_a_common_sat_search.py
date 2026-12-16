"""How many full headers can a menu cover on one SAT search?

Queries use (u,b) and all reply tables are deterministic. An unweighted
enumerator checks the finite threshold against the actual signed lifts.
The complete SAT test never uses the witness to choose a deletion.
"""

from collections import Counter
from functools import lru_cache
from itertools import product
from types import SimpleNamespace

from deleting_the_least_supported_sat_prefix_index import prune, satisfies
from testing_public_index_bits_in_signed_pruning import (
    HashBody, parse, public_rows, read_source, solutions, verify,
)


def bit(x):
    return x.bit_count() % 2


@lru_cache(None)
def code(i, m):
    return sum((b ^ bit(i & u)) << (2*u+b)
               for u, b in product(range(m), (0, 1)))


def bent(k, a, upper):
    """Fourier support on the 2a-dimensional coset with these upper bits."""
    assert 0 <= 2*a <= k and 0 <= upper < 1 << (k-2*a)
    half = (1 << a)-1
    def vote(u, b):
        return b ^ bit(upper & (u >> (2*a))) ^ bit(u & (u >> a) & half)
    return sum(vote(u, b) << (2*u+b) for u in range(1 << k) for b in (0, 1))


def signed(m, target, guess):
    return 2*m - 2*(target ^ guess).bit_count()


def correlations(k, votes):
    m = 1 << k
    out = [tuple(signed(m, code(i, m), v) for v in votes) for i in range(m)]
    assert all(sum(x*x for x in col) <= (2*m)**2 for col in zip(*out))
    return out


def collision(k, truth, replies):
    n = 2 << k
    group = Counter(((truth >> i) & 1, (replies >> i) & 1) for i in range(n))
    assert all(sum(group[b, j] for j in (0, 1)) == n//2 for b in (0, 1))
    return sum(group[0, j]*group[1, j] for j in (0, 1))


def schedules():
    tested = 0
    for k in range(1, 9):
        m = 1 << k
        for a in range(k//2+1):
            tables = tuple(bent(k, a, h) for h in range(m >> (2*a)))
            for i, scores in enumerate(correlations(k, tables)):
                for h, x in enumerate(scores):
                    size = 2*m >> a
                    assert abs(x) == (size if h == i >> (2*a) else 0)
                    tested += 1
    histogram = Counter()
    m = 8
    # All predictions on these 16 positions, including rules that do
    # not commute with the public orientation b.
    for r in range(1 << (2*m)):
        hits = sum(abs(signed(m, code(i, m), r)) >= m for i in range(m))
        histogram[hits] += 1
    assert max(histogram) == 4
    print('coset entries', tested, 'half-correlation hits', sorted(histogram.items()))


def trial(n, clauses, k, count, stages, voters, shift):
    """Run every restart. Only the independent end check knows which was true."""
    m = 1 << k
    failed = []
    stats = Counter()

    def visit(weights, path):
        slot = len(path)
        stats['runs'] += 1
        if slot == stages:
            assert sum(weights)*m**stages <= count*(2*m)**(2*stages)
            failed.append((path, weights))
            return None

        def drop(menu):
            votes = voters(slot, path, menu)
            assert len(votes) == count
            scores = correlations(k, votes)
            costs = [tuple(w*s*s for w, s in zip(weights, row)) for row in scores]
            j = min(range(m), key=lambda i: sum(costs[i]))
            assert sum(costs[j])*m <= (2*m)**2 * sum(weights)
            return menu.codes.index(j), (votes, costs[j])

        val, removed = prune(n, clauses, k, tuple(i ^ shift(slot) for i in range(m)), drop)
        if val is not None:
            assert satisfies(clauses, val)
            return val
        for menu, position, (votes, after) in removed:
            j = menu.codes[position]
            found = visit(after, path+((menu, j, votes),))
            if found is not None:
                return found
        return None

    answer = visit((1,)*count, ())
    return answer, failed, stats


def source(allowed):
    return tuple(tuple((-j if x >> (j-1) & 1 else j) for j in range(1, 4))
                 for x in range(8) if x not in allowed)


def headers():
    # Exactly one of the four public product-table voters has been removed.
    pool = tuple(product((0, 1), repeat=2))
    shift = lambda slot: 4*slot
    small = tuple(t for t in pool if t != (1, 0))
    summary = Counter()
    for truths in range(256):
        allowed = {x for x in range(8) if truths >> x & 1}
        clauses = source(allowed)
        for exp, indices in enumerate((small, pool)):
            def respond(slot, path, menu):
                return tuple(bent(3, 1, i[slot]) for i in indices)
            win, paths, _ = trial(3, clauses, 3, len(indices), 2, respond, shift)
            if win is not None:
                assert win in allowed
                summary[exp, 'found'] += 1
                continue
            assert len(paths) == 1
            summary[exp, 'empty' if not allowed else 'failed YES'] += 1
            if not allowed:
                continue
            assert allowed == {1} and not exp
            path, mass = paths[0]
            assert not any(mass)
            for menu, j, _ in path:
                assert {menu.value(x) for x in allowed} == {j}
            assert [j for _, j, _ in path] == [4, 0]
            print('common rank labels', [j for _, j, _ in path])
    print('all truth sets', dict(summary))
    assert summary[0, 'failed YES'] == 1 and not summary[1, 'failed YES']
    return small, pool


def adaptive():
    # Genuine feedback across, but never inside, a full header.
    def votes(slot, path, menu):
        last = sum(i+1 for old, i, _ in path)
        return tuple(bent(2, 0, (i + last + slot*i + menu.prefixes[0]) % 4)
                     for i in range(7))
    summary = Counter()
    for x in range(8):
        for y in range(x, 8):
            available = {x, y}
            win, paths, stats = trial(3, source(available), 2, 7, 2, votes,
                                       lambda _: 0)
            summary.update(stats)
            if win is not None:
                assert win in available
                summary['found'] += 1
                continue
            actual = []
            for path, costs in paths:
                if all({menu.value(z) for z in available if menu.valid(z)} == {j}
                       for menu, j, _ in path):
                    actual.append(path)
                    assert not any(costs)
            assert actual
            summary['candidate'] += len(paths)
            summary['true'] += len(actual)
    print('prior labels', dict(summary))
    assert summary['candidate'] > summary['true'] > 0


def original(small, pool):
    # The true prefix x=1 has an extra unmeasured bit 6. Its low
    # digit is flipped by slot 4 into bit 5, high digit of the label.
    cnf = source({1}) + tuple((-1 if x else 1, -4 if y else 4,
                               5 if x ^ y else -5)
                              for x, y in product((0, 1), repeat=2))
    p = HashBody(6, cnf)
    blank = SimpleNamespace(**{k: getattr(p, k) for k in
                             ('mark', 'n', 'names', 'old', 'prefix', 'D',
                              'start', 'width_bits')}, source=())
    print('physical sizes', len(cnf), p.n, len(p.base))
    calls = 0
    for sign in (0, 1):
        hit = {}
        for slot in (0, 1):
            raw = [16 | slot]+[0]*(p.q-2)
            target = exact = 0
            seen = []
            for u in range(8):
                for b in (0, 1):
                    mark = b | (8 if u & 1 else 0) | (4 if u & 2 else 0) | (32 if u & 4 else 0)
                    h = p.history(1, 4, raw, mark, sign)
                    arms = public_rows(p, None, h)
                    _, eq, pins, mask = parse(blank, arms)
                    old = tuple(sorted(read_source(blank, arms[1])))
                    assert set(old) == set(cnf) and eq == (16 | slot,)
                    public_slot = eq[0] & 1
                    question = 2*((mask >> 3 & 1) + (mask >> 1 & 2) +
                                  (mask >> 3 & 4)) + (mask & 1)
                    assert public_slot == slot and question == 2*u+b
                    seen.append(pins[:p.start])
                    real = set()
                    words = tuple(solutions(old, 6, [4 if public_slot else -4]))
                    assert len(words) == 2
                    for w in words:
                        stated = bit(mask & (2*w+1)) ^ pins[-1]
                        real.add(stated)
                        for bank in (0, 1):
                            assert verify(p, pins, bank, arms[bank],
                                          p.complete(pins, bank, [w])) == (bank == stated)
                            calls += 1
                    val, = real
                    target |= (val ^ sign) << question
                    # Read the entire supplied source and answer using one extension.
                    exact |= bit(mask & (2*words[0]+1)) << question
            assert len(set(seen)) == 1 and target == exact == code(4 ^ (4*slot), 8)
            scores = tuple(signed(8, target, bent(3, 1, i[slot])) for i in pool)
            same = tuple(collision(3, target, bent(3, 1, i[slot])) for i in pool)
            assert signed(8, target, exact) == 16
            hit[slot] = {i for i, v in zip(pool, scores) if abs(v) >= 8}
            print('sign, slot, numerators, opposite collisions', sign, slot, scores, same)
        assert hit[0] & hit[1] == set(pool)-set(small)
    print('full signed arms', calls)


if __name__ == '__main__':
    schedules()
    small, full = headers()
    adaptive()
    original(small, full)
