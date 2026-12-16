"""Check simultaneous prediction on the binary and ternary slices.

The large parameters are integer bounds. The exact character computations
below are on the same two small blocks as the literal signed checker.
"""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import comb

from one_public_program_against_both_modular_reader_lists import answers, reply


def mode(v, q):
    return max(range(q), key=v.count)


def center(a, q):
    b = mode(a, q)
    return b, tuple((x-b) % q for x in a)


def near(a, q):
    return a.count(mode(a, q))-a.count(0)


def words(q, length):
    return tuple(product(range(q), repeat=length))


def spectrum(q, universe, keep):
    """Support of the transform in characteristic different from q.

    For q=2, use -1 in F3. For q=3, powers 1,X,X+1 in F4 where
    X^2=X+1. Addition there is bitwise XOR. Normalization is nonzero.
    """
    support = set()
    for a in universe:
        acc = 0
        for x in keep:
            e = -sum(u*v for u, v in zip(a, x)) % q
            if q == 2:
                acc = (acc+(-1)**e) % 3
            else:
                acc ^= (1, 2, 3)[e]
        if acc:
            support.add(a)
    return support


def weight(a):
    return sum(x != 0 for x in a)


def profiles(q):
    assert q in (2, 3)
    n = 3 if q == 2 else 2
    d = 2 if q == 2 else 1
    voter = 3 if q == 2 else 2
    raw = words(q, 2*n)
    zset = words(2, 2)

    def fill(x):
        if q == 2:
            return ((x[:n], (0, 1)), (x[n:], (2, 2)))
        return (((1, 1, 1), x[:n]), ((0, 0, 0), x[n:]))

    def degree(S):
        return max((max(weight(a[:n]), weight(a[n:])) for a in S), default=0)

    legal = {x: answers(fill(x)) for x in raw if max(answers(fill(x))) < 2}
    # The other alphabet has fixed sums in {0,1}. Thus each binary
    # label vector determines the two q-residues on the varied side.
    frozen = tuple(sum(fill(raw[0])[i][1 if q == 2 else 0]) % (3 if q == 2 else 2)
                   for i in range(2))
    sizes = []
    stats = Counter()
    for err in zset:
        def run(x, z, j):
            return reply(fill(x), j, z[:j])[voter] ^ err[j]
        agree = {x for x, y in legal.items() if all(run(x, y, j) == y[j] for j in range(2))}
        sizes.append(len(agree))
        gate = {}
        for z in zset:
            terms = [{x for x in raw if run(x, z, j) == z[j]} for j in range(2)]
            for term in terms:
                D = degree(spectrum(q, raw, term))
                assert D <= d
                stats['largest factor'] = max(stats['largest factor'], D)
            gate[z] = terms[0] & terms[1]
            D = degree(spectrum(q, raw, gate[z]))
            assert D <= 2*d
            stats['largest product'] = max(stats['largest product'], D)
        for x in agree:
            z, = [b for b in zset if x in gate[b]]
            assert z == legal[x]
            no_feedback = tuple(run(x, (0, 0), j) for j in range(2))
            stats['wrong without prefix'] += no_feedback != z
            sums = tuple(z[i] ^ frozen[i] for i in range(2))
            assert sums == (sum(x[:n]) % q, sum(x[n:]) % q)
            for a in raw:
                u, left = center(a[:n], q)
                v, right = center(a[n:], q)
                before = sum(b*y for b, y in zip(a, x))
                after = sum(b*y for b, y in zip(left+right, x)) + u*sums[0]+v*sums[1]
                assert (before-after) % q == 0
                stats['character reconstructions'] += 1
    assert sum(sizes) == 4*q**(2*(n-1)) and stats['wrong without prefix'] > 0
    print('vary q', q, 'counts per prescribed error', sizes, dict(stats))


def displaced(q, n, D):
    peak = 0
    touched = set()
    shifts = []
    for k in range(D+1):
        for idx in combinations(range(n), k):
            for v in product(range(1, q), repeat=k):
                shifts.append(tuple(zip(idx, v)))
    space = words(q, n)
    for a in space:
        _, b = center(a, q)
        assert near(b, q) == 0
        for shift in shifts:
            x = list(b)
            for j, value in shift:
                x[j] = (x[j]+value) % q
            touched.add(tuple(x))
            peak = max(peak, near(tuple(x), q))
    W = sum(near(a, q) <= 2*D for a in space)
    assert peak == 2*D and len(touched) <= W
    print('modal q,n,D', q, n, D, 'moves', len(space)*len(shifts),
          'peak', peak, 'reached', len(touched), 'bound', W)


def large(b, t, d, G, r, eta):
    """Finite upper bound on bad probability relative to perfect balance."""
    n = 3*b*b
    tail = sum(comb(t, i) for i in range(r+1))
    # Single row. The number of near-maxima minus one is at most
    # the number of pairs within 2*t*d. Condition on the pair frequency.
    excess = 3*(Fraction(2, n)+Fraction(2*t*d+1, b))
    ratio = Fraction(2*G*tail, comb(t, t//2))*(1+excess)**t/(1-eta)
    print('symbolic n,t,d,G,r', n, t, d, G, r, 'eta', eta, 'union ratio', float(ratio))
    return ratio


def retained(t, G, s):
    """Bare collision test on all balanced words, modulo complementation."""
    assert t % 2 == 0
    full = (1 << t)-1
    domain = {y for y in range(full+1) if y.bit_count() == t//2}
    centers = sorted({min(y, y ^ full) for y in domain})
    assert len(centers) == comb(t, t//2)//2
    lists = [centers[i << s:(i+1) << s] for i in range(G)]
    hit = set()
    for y in domain:
        for table in lists:
            if not table:
                continue
            # Return just one index to this reader, valid on every request.
            advice = min(range(len(table)), key=lambda j: min(
                (y ^ table[j]).bit_count(), (full ^ y ^ table[j]).bit_count()))
            assert advice < 1 << s
            reply = sum(((table[advice] >> j) & 1) << j for j in range(t))
            if reply in (y, y ^ full):
                hit.add(y)
    assert len(hit) == 2*min(G << s, len(centers))
    print('balanced words covered t,G,s', t, G, s, len(hit), 'of', len(domain))


if __name__ == '__main__':
    profiles(2)
    profiles(3)
    displaced(2, 8, 2)
    displaced(3, 6, 2)
    assert large(256, 12, 1, 4, 1, Fraction(1, 16)) > 1
    assert large(512, 12, 1, 4, 1, Fraction(1, 16)) < 1
    assert large(4096, 22, 1, 4, 5, Fraction(1, 16)) < 1
    retained(12, 7, 6)
    retained(12, 8, 6)
