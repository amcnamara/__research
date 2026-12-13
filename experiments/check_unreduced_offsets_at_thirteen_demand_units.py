"""Compare one() with packet sums, direct placements and the raw affine offsets."""
from collections import Counter
from itertools import product
from random import Random

from one_decisive_count_from_independent_demand_intervals import one
from two_centered_tests_and_a_mixed_charge_with_thirteen_units import Many


def collapse(p, t):
    """Sum original linked packets as integers. Keep the q-sized offsets."""
    fields = {3: [], 5: []}
    current = Counter()
    for q, seq, fresh in p.packets:
        for lit in seq:
            j = abs(lit)
            if j in (1, p.last):
                current[()] += (t if j == 1 else p.sign) ^ int(lit < 0)
            else:
                current[(2*j-1,)] += 1 if lit > 0 else -1
                current[()] += int(lit < 0)
        if not fresh:
            assert all(not k or not a or k[0] in p.ids for k, a in current.items())
            fields[q].append({k: a for k, a in current.items() if a})
            current.clear()
    assert not current
    return fields


def mixed(raw, rng):
    fields = {}
    for q, (u, v) in raw.items():
        # Independent nonsingular changes and a redundant reversed row.
        while True:
            a, b, c, d = (rng.randrange(-9, 10) for _ in range(4))
            if (a*d-b*c) % q:
                break
        fields[q] = [{k: x*u.get(k, 0)+y*v.get(k, 0) for k in u.keys() | v.keys()}
                     for x, y in ((a, b), (c, d), (-a, -b))]
    return fields


def endpoints(p, weight):
    # Evaluate extrema on actual witnesses, no center or median.
    base = {}
    choices = []
    for pool in p.pools:
        delta = {}
        for i in pool:
            j = p.ids[i]
            base[j] = int(p.mask[i] < 0)
            delta[j] = (1-2*base[j])*weight[j]
        choices.append(sorted(delta, key=delta.get))
    values = []
    for high in (False, True):
        word = base.copy()
        for names in choices:
            if high:
                names = names[::-1]
            counts = range(60, len(names)-59)

            def gain(k):
                return sum((1-2*base[j])*weight[j] for j in names[:k])
            for j in names[:(max if high else min)(counts, key=gain)]:
                word[j] ^= 1
        values.append(cost(word, weight))
    return values


def cost(word, weight):
    return sum(abs(a) for j, a in weight.items() if word[j] == (a > 0))


def image(p, x):
    return {j: b ^ int(v < 0) for j, b, v in zip(p.ids, x, p.mask, strict=True)}


def residual(row, x):
    return row.get((), 0)+sum(a*x[k[0]] for k, a in row.items() if k)


def crosscheck(p, t, rows, projected, weight, rhs):
    for q, block in rows.items():
        # Match coefficients, not offsets. Then test all bases at the same raw word.
        pairs = [(a, b) for a, b in product(range(q), repeat=2) if all(
            (a*block[0].get((j,), 0)+b*block[1].get((j,), 0)-w) % q == 0
            for j, w in weight.items())]
        (a, b), = pairs
        offset = sum(max(0, -w) for w in weight.values())
        offset -= a*block[0].get((), 0)+b*block[1].get((), 0)
        word = image(p, p.separate(t, q))
        assert all(residual(row, word) % q == 0 for row in block+list(projected[q]))
        assert offset % q == cost(word, weight) % q == rhs[q]


def run(sign, extra, subset):
    rng = Random(5724+sign+17*extra+199*subset)
    p = Many(1, sign, rng.randrange(10**6), extra, subset)
    tests = hits = 0
    for t in (0, 1):
        raw = collapse(p, t)
        projected = p.numbered(t, {})
        for q in raw:
            assert len(projected[q]) == 2

            def span(pair):
                f, g = pair
                keys = ((),) + tuple((j,) for j in p.ids)
                return {tuple((a*f.get(k, 0)+b*g.get(k, 0)) % q for k in keys)
                        for a, b in product(range(q), repeat=2)}
            # The two affine descriptions agree, including the constant term.
            assert len(span(raw[q])) == q*q
            assert span(projected[q]) == span(raw[q])
        if t == sign or extra:
            x = p.joint(t)
            assert all(residual(row, image(p, x)) % q == 0 for q in raw for row in raw[q])
            score = p.score(t, x)
            assert score == p.sizes()
            print('actual sites sign trial clauses', p.n, sign, t, score[1])
        for flip in range(16):
            groups = [(tuple((p.ids[i], int(p.mask[i] > 0) ^ ((flip >> j) & 1))
                             for i in pool), len(pool)-120) for j, pool in enumerate(p.pools)]
            rng.shuffle(groups)
            ids = rng.sample(p.ids, p.n)
            fields = mixed(raw, rng)
            for arbitrary in (False, True):
                answer = one(fields, ids, groups, arbitrary=arbitrary)
                tests += 1
                assert bool(answer) == (t != sign and not extra and (arbitrary or not subset))
                if not answer:
                    continue
                hits += 1
                w, rhs = answer
                weight = dict(zip(ids, w, strict=True))
                crosscheck(p, t, raw, projected, weight, rhs)
                lo, hi = endpoints(p, weight)
                assert (lo, hi) == ((60, 73) if subset else (360, 373))
                assert not any(all(j % q == rhs[q] for q in raw) for j in range(lo, hi+1))
    print('sign extra subset tests exclusions', sign, extra, subset, tests, hits, flush=True)


def interpolation():
    for d in (9, 10):
        actual = {(a, b) for a, b in product(range(d+1), range(2)) if (a+4*b) % 15 == 14}
        assert actual == ({(10, 1)} if d == 10 else set())
    for j, counts in enumerate([(0, 0), (2, 0), (3, 3), (2, 0), (3, 3), (5, 3), (4, 0)], 1):
        h = (4*j+7) % 15-7
        support = {j*a+h*b for a, b in product(range(10), range(2))}
        allowed = {z for z in range(min(support), max(support)+1) if (z+j) % 15 == 0}
        assert (len(allowed), len(allowed & support)) == counts
    span = {2*a-7*b for a, b in product(range(10), range(2))}
    hits = {i for i in range(min(span), max(span)+1) if i % 15 == 13}
    assert hits == {-2, 13} and not hits & span
    print('primitive doubled lift', min(span), max(span), sorted(hits), 'attained', len(span & hits))


if __name__ == '__main__':
    interpolation()
    for extra, subset in [(0, False), (1, False), (0, True)]:
        for sign in (0, 1):
            run(sign, extra, subset)
