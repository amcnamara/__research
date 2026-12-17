"""The direct one-symbol test after replacing rational labels by trits.

Compute every conditional response without a witness. Verify the exact
coefficient and every squared prefix weight from a pair of responses.
"""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product

from multiplying_separate_clause_guesses_on_the_same_address_reprints import (
    bit, chosen, clauses, n, options,
)


p = 3
trits = range(p)
queries = tuple(product(trits, repeat=n))
binary = tuple(product(range(2), repeat=n))
sites, trades, squares = options()


def dot(u, v):
    return sum(x*y for x, y in zip(u, v)) % p


def direct():
    x, = (x for x in range(1 << n) if min(chosen(x)[n:]))
    return tuple(bit(x, j) for j in range(n))


def probe(u, mode):
    # Independent uniform options on every site. Move a charge to an
    # occurrence by adding a potential to the shared true port.
    base, coefficients = 0, [list(u), {}]
    if mode in ('first', 'adaptive'):
        for i in range(n):
            rows = [(j, b, c) for j, b, c in trades[i][1:]]
            off = u[(i+1) % n] if mode == 'adaptive' else 0
            j, _, _ = rows[off % len(rows)]
            r, = (r for r, t in enumerate(clauses[j-n]) if abs(t) == i+1)
            coefficients[1][j, r] = u[i]
            coefficients[0][i] -= u[i]
            base += u[i]
    weights = [int(j == base % p) for j in trits]
    for j, row in enumerate(sites):
        nxt = [0]*p
        for b in row:
            if j < n:
                s = b*coefficients[0][j]
            else:
                s = -sum(coefficients[1].get((j, r), 0) *
                         (1 ^ bit(b, r) ^ int(t < 0))
                         for r, t in enumerate(clauses[j-n]))
            for i, z in enumerate(weights):
                nxt[(i+s) % p] += z
        weights = nxt
    assert sum(weights) == 2**n * 7**len(clauses)
    return tuple(weights)


def real_inner(u, v):
    return 3*sum(a*b for a, b in zip(u, v))-sum(u)*sum(v)


def rotated(count, t):
    return [count[(j+t) % p] for j in trits]


def energy(data, prefix):
    # Two independent estimates, common suffix, average over both prefixes.
    grouped = defaultdict(lambda: [0]*p)
    for u, row in data.items():
        target = grouped[u[len(prefix):]]
        for i, c in enumerate(rotated(row, dot(prefix, u))):
            target[i] += c
    return F(sum(real_inner(v, v) for v in grouped.values()),
             2*total**2*p**(n+len(prefix)))


def coefficients(data):
    # Independent direct summation for the small control only.
    out = {}
    for b in queries:
        v = [0]*p
        for u, row in data.items():
            for j, t in enumerate(rotated(row, dot(u, b))):
                v[j] += t
        out[b] = F(real_inner(v, v), 2*(total*p**n)**2)
    return out


total = 2**n * 7**len(clauses)


def compare(mode, word):
    data = {u: probe(u, mode) for u in queries}
    prob = {b: F(sum(v[dot(u, b)] for u, v in data.items()), total*p**n)
            for b in binary}
    fake = sum(prob.values())/len(binary)
    excess = prob[word]-fake
    coeff = coefficients(data)
    assert sum(coeff.values()) <= 1
    for i in range(n+1):
        for w in product(range(2), repeat=i):
            assert energy(data, w) == sum(y for b, y in coeff.items() if b[:i] == w)
    assert coeff[word] >= ((p*prob[word]-1)/(p-1))**2
    if mode != 'adaptive':
        # The chosen occurrence can be read without ANY trit queries.
        mass = F(1)
        for i, term in enumerate(clauses):
            if mode == 'uniform':
                mass = F(1, 2**n)
                break
            exposed = [(r, abs(t)-1, t < 0) for r, t in enumerate(term)
                       if trades[abs(t)-1][1][0] == n+i]
            a = sum(all(bit(b, r) ^ neg == word[j] for r, j, neg in exposed)
                    for b in range(1, 8))
            mass *= F(a, 7)
        assert prob[word] == F(1, p) + F(p-1, p)*mass
        assert coeff[word] == mass**2
        assert fake == F(1, p)+F(p-1, p)*F(1, 1 << n)
    # Exact finite exhaustive prefix decoder, with the publicly stipulated
    # threshold, independent of the witness. No sample noise in this check.
    threshold = F(1, 4096)
    live = [()]
    widths = []
    for _ in range(n):
        live = [w+(b,) for w in live for b in range(2)
                if energy(data, w+(b,)) >= threshold]
        widths.append(len(live))
    verified = [b for b in live if min(chosen(sum(t << j for j, t in enumerate(b)))[n:])]
    assert word in verified
    print(mode, 'true', prob[word], 'common fake', fake, 'excess', excess,
          'word energy', coeff[word], 'widths', widths)


def boundary(word):
    # A controller doing direct search before sampling may leave the
    # variables whose coefficients vanish entirely free.
    free = 0
    for u in queries:
        idx = [j for j, t in enumerate(u) if t == 0]
        free += len(idx)
        for w in product(range(2), repeat=len(idx)):
            other = list(word)
            for j, val in zip(idx, w):
                other[j] = val
            assert dot(other, u) == dot(word, u)
    assert free*p == n*len(queries)
    print('free after reading solution', F(free, n*len(queries)))


if __name__ == '__main__':
    sol = direct()
    for mode in ('uniform', 'first', 'adaptive'):
        compare(mode, sol)
    boundary(sol)
