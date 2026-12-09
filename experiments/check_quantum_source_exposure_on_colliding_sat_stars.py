"""Exact noncommuting increments when three independent quantum SAT sources overlap."""

from fractions import Fraction as F
from functools import cache
from itertools import combinations, permutations, product
from math import prod

import numpy as np


STARS = ((0, 1, 2, 3), (0, 1, 4, 5), (1, 2, 3, 6))
ACTIVE = (set(STARS[0]), {0, 1}, {1, 2, 3})
SITES = range(7)
I = np.eye(2, dtype=object)
X = np.array([[0, 1], [1, 0]], dtype=object)
Z = np.diag([1, -1]).astype(object)


def factors(site):
    return tuple(q for q, star in enumerate(STARS) if site in star)


def tensor(matrices):
    result = np.ones((1, 1), dtype=object)
    for matrix in matrices:
        result = np.kron(result, matrix)
    return result


def number(bits):
    return sum(x << j for j, x in enumerate(reversed(bits)))


def prob(site, q, bit):
    if site not in ACTIVE[q]:
        return F(bit == 0)
    return (F(9,25), F(16,25))[bit]


@cache
def observable(site):
    qs = factors(site)
    d = len(qs)
    unit = tensor([I]*d)
    effect = unit * F(1,2)
    for i, q in enumerate(qs):
        zmean = prob(site,q,0)-prob(site,q,1)
        local = [I]*d
        local[i] = X + (-1)**(site+q)*(Z-zmean*I)
        effect += tensor(local)*F(1,16*d)
        for j in range(d):
            if j != i:
                mixed = [I]*d
                mixed[i], mixed[j] = Z, X
                effect += tensor(mixed)*F((-1)**(site+q+j),16*d*d)
    # The deviation from I/2 has norm at most 3/16 + 1/16.
    assert np.array_equal(effect, effect.T)
    return effect


@cache
def partial(site, opened):
    """Evaluate the unrevealed tensor factors in their true marginal states."""
    qs = factors(site)
    labels = list(product((0,1), repeat=len(qs)))
    hidden = [i for i,q in enumerate(qs) if not opened >> q & 1]
    effect = observable(site)
    result = np.zeros_like(effect)
    for a, left in enumerate(labels):
        for b, right in enumerate(labels):
            if any(left[i] != right[i] for i in hidden):
                continue
            for values in product((0,1), repeat=len(hidden)):
                l, r = list(left), list(right)
                weight = F(1)
                for i, bit in zip(hidden, values, strict=True):
                    l[i] = r[i] = bit
                    weight *= prob(site, qs[i], bit)
                result[a,b] += weight*effect[number(l),number(r)]
    return result


def weighted_norm(site, matrix):
    qs = factors(site)
    squared = matrix.T @ matrix
    return sum(squared[number(bits),number(bits)] * prod(prob(site,q,b) for q,b in zip(qs,bits,strict=True))
               for bits in product((0,1),repeat=len(qs)))


@cache
def density_entries(star):
    """Nonzero bra/ket contributions after tracing the other sites of the global pure state."""
    branches = []
    for bits in product((0,1), repeat=3):
        amplitude = prod((F(3,5), F((-1)**q*4,5))[b] for q,b in enumerate(bits))
        addresses = [number([bits[q] if site in ACTIVE[q] else 0 for q in factors(site)]) for site in SITES]
        branches.append((amplitude, addresses))
    entries = []
    for amplitude, rows in branches:
        for other, cols in branches:
            if all(rows[v] == cols[v] for v in SITES if v not in star):
                entries.append((amplitude*other, tuple((rows[v],cols[v]) for v in star)))
    return entries


def expect(star, matrices):
    return sum(weight*prod(m[entry] for m,entry in zip(matrices,addresses,strict=True))
               for weight, addresses in density_entries(star))


def differential(star, direction, center, selected):
    return expect(star, [direction[i] if i in selected else center[i] for i in range(len(star))])


def verified_step(star, earlier, later, signs):
    old, new = [], []
    for v, flip in zip(star,signs,strict=True):
        first, second = partial(v,earlier), partial(v,later)
        if flip:
            identity = np.eye(len(first),dtype=object)
            first, second = identity-first, identity-second
        old.append(first)
        new.append(second)
    diff = [b-a for a,b in zip(old,new,strict=True)]
    moving = [i for i,d in enumerate(diff) if np.any(d)]
    first_order = sum(differential(star,diff,old,(i,)) for i in moving)
    assert first_order == 0
    change = expect(star,new)-expect(star,old)
    middle = [(a+b)*F(1,2) for a,b in zip(old,new,strict=True)]
    # Simpson integration of (1-t) times the second derivative is exact through degree four.
    def second_order(center):
        return 2*sum(differential(star,diff,center,pair) for pair in combinations(moving,2))
    assert change == (second_order(old) + 2*second_order(middle))/6
    mass = sum(weighted_norm(v,d) for v,d in zip(star,diff,strict=True))
    k = len(moving)
    assert 2*abs(change) <= max(0,k-1)*mass
    if change < 0 and k >= 3:
        assert 4*change**2 <= 3*mass**2  # L_1 = sqrt(3).
    commutes = all(np.array_equal(a@d,d@a) for a,d in zip(old,diff,strict=True))
    return change, commutes


def check():
    assert sorted(len(set(s)&set(t)) for s,t in combinations(STARS,2)) == [1,2,3]
    energies = 0
    tested = negative = noncommuting = external_losses = 0
    for order in permutations(range(3)):
        by_site = [F(0)]*7
        opened = 0
        for q in order:
            more = opened | (1<<q)
            for v in SITES:
                diff = partial(v,more)-partial(v,opened)
                by_site[v] += weighted_norm(v,diff)
            for p,star in enumerate(STARS):
                for signs in product((0,1),repeat=4):
                    delta, commutes = verified_step(star,opened,more,signs)
                    tested += 1
                    negative += delta < 0
                    noncommuting += not commutes
                    external_losses += p != q and delta < 0 and not commutes
            opened = more
        for v in SITES:
            half = np.eye(len(observable(v)),dtype=object)*F(1,2)
            assert np.array_equal(partial(v,0),half)
            assert np.array_equal(partial(v,7),observable(v))
            assert by_site[v] == weighted_norm(v,observable(v)-half) <= F(1,4)
            energies += 1
    assert noncommuting and external_losses and negative
    print('Exact signed source steps, decreases, noncommuting steps and outside noncommuting decreases',
          tested, negative, noncommuting, external_losses, flush=True)
    print('Weighted energy identities on the three colliding pivotal sources', energies)


if __name__ == '__main__':
    check()
