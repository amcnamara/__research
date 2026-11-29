"""Exact checks for the left-test extension of the folded 3S analysis."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import comb


def subsets(mask):
    value = mask
    while True:
        yield value
        if not value:
            return
        value = (value - 1) & mask


def fold(bits, domain):
    other = bits ^ domain
    return min(bits, other), int(other < bits)


def character(subset, word):
    return (-1) ** (subset & word).bit_count()


def flip_masks(f, projection, num, den):
    """Bit one in f encodes true; elsewhere the right answer always flips."""
    count = len(projection)
    active = sum(1 << y for y, x in enumerate(projection) if f & (1 << x))
    forced = ((1 << count) - 1) ^ active
    active_count = active.bit_count()
    for extra in subsets(active):
        flips = extra.bit_count()
        weight = den ** (count - active_count) * num**flips * (den-num)**(active_count-flips)
        yield forced | extra, weight


def literal_kernels():
    # Both projection patterns have four right inputs and two left inputs.
    # This exhausts every odd Boolean right oracle and every Boolean left
    # analysis function, including constants and nonconstant even functions.
    left_tests = [tuple(1 - 2 * ((mask >> f) & 1) for f in range(4))
                  for mask in range(16)]
    left_spectra = [[sum(t[f] * character(alpha, f) for f in range(4))
                     for alpha in range(4)] for t in left_tests]
    counts = even_wins = 0
    for projection, den in product(((0, 0, 1, 1), (0, 0, 0, 1)), (3, 4)):
        flip_laws = [tuple(flip_masks(f, projection, 1, den)) for f in range(4)]
        kernel = {}
        for beta in range(16):
            fibre = [sum(1 for j, x in enumerate(projection) if x == i and beta & (1 << j))
                     for i in range(2)]
            for alpha in range(4):
                factor = 1
                for i, s in enumerate(fibre):
                    orientation = -1 if alpha & (1 << i) else 1
                    factor *= ((-1)**s * den**s + orientation * (den - 2)**s)
                kernel[alpha, beta] = factor * den ** (4 - beta.bit_count())
                direct = sum(character(alpha, f) * character(beta, m) * w
                             for f, law in enumerate(flip_laws) for m, w in law)
                assert direct == kernel[alpha, beta]
            if beta.bit_count() % 2:
                assert kernel[0, beta] <= 0
        for code in range(256):
            half = [1 - 2 * ((code >> j) & 1) for j in range(8)]
            right = half + [-value for value in reversed(half)]
            coeff = [sum(character(beta, g) * right[g] for g in range(16))
                     for beta in range(16)]
            assert all(value == 0 for j, value in enumerate(coeff) if j.bit_count() % 2 == 0)
            pair = [sum(right[g] * right[g ^ w] for g in range(16)) for w in range(16)]
            cond = [sum(pair[m] * weight for m, weight in law) for law in flip_laws]
            base = sum(cond)
            assert base <= 0
            strongest_odd = max(sum(x*y for x,y in zip(t, cond))
                                for t in left_tests if all(t[f] == -t[3 ^ f] for f in range(4)))
            even_wins += int(sum(abs(c) for c in cond) > strongest_odd)
            for left, spectrum in zip(left_tests, left_spectra):
                direct = sum(t * c for t, c in zip(left, cond))
                empty, nonempty = 0, 0
                for alpha, value in enumerate(spectrum):
                    contribution = value * sum(v*v * kernel[alpha, beta] for beta,v in enumerate(coeff))
                    if alpha:
                        nonempty += contribution
                    else:
                        empty = contribution
                assert (empty + nonempty) == direct * 64
                assert abs(empty) <= -base * 64
                counts += 1
    assert even_wins
    return counts, even_wins


def proper_source_pairs():
    # One genuine three-variable clause, all false corners, all left choices,
    # and the full seven-point satisfying right domain.
    rows = proper = honest = 0
    for forbidden, pivot in product(range(8), range(3)):
        domain = 255 ^ (1 << forbidden)
        for f in range(4):
            truth = sum(1 << y for y in range(8) if f & (1 << ((y >> pivot) & 1)))
            optional = domain & truth
            forced = domain ^ optional
            for extra in subsets(optional):
                rel = forced | extra
                for g in subsets(domain):
                    h = g ^ rel
                    x, nx = fold(g, domain)
                    y, ny = fold(h, domain)
                    assert fold(domain ^ g, domain) == (x, 1-nx)
                    assert fold(domain ^ h, domain) == (y, 1-ny)
                    assert domain & ~(truth | g | h) == 0
                    assert domain & ~(truth | (domain ^ g) | (domain ^ h)) == 0
                    rows += 1
                    proper += int(x != y)
                    honest += 2 * domain.bit_count()
    return rows, proper, honest


def small_address_lists():
    projection = (0, 0, 0, 1)
    lists = defaultdict(Counter)
    for f in range(4):
        v, s = fold(f, 3)
        for m, weight in flip_masks(f, projection, 1, 3):
            for g in range(16):
                x,nx = fold(g, 15)
                y,ny = fold(g ^ m, 15)
                lists[v,s][x,nx,y,ny] += weight
    for rows in lists.values():
        for (x,nx,y,ny), weight in rows.items():
            assert rows[x,1-nx,y,1-ny] == weight
    return lists


@lru_cache(maxsize=None)
def price(a, b, p, q):
    first = [comb(a,i)*p**i*(1-p)**(a-i) for i in range(a+1)]
    second = [comb(b,j)*q**j*(1-q)**(b-j) for j in range(b+1)]
    return sum(min(i,j)*u*v for i,u in enumerate(first) for j,v in enumerate(second))/(a+b)


def clone_and_deletion():
    old = small_address_lists()
    trimmed = {vs: Counter({k:w for k,w in row.items() if k[0] != k[2]})
               for vs,row in old.items()}
    original = sum(q.total() for q in old.values())
    collisions = original - sum(q.total() for q in trimmed.values())
    for v in {v for v,s in old}:
        minimal = min(trimmed[v,s].total() for s in (0,1))
        for s in (0,1):
            rows = trimmed[v,s]
            surplus = rows.total()-minimal
            for key in list(rows):
                remove = min(rows[key],surplus)
                rows[key] -= remove
                surplus -= remove
            assert surplus == 0
    total = sum(q.total() for q in trimmed.values())
    lost = original-total
    assert 0 < lost <= 2*collisions and total > 0
    # Bit r at a folded address is the false flag before applying the sign.
    def coherent(bit_word, rows):
        return sum(w for (x,nx,y,ny),w in rows.items()
                   if ((bit_word >> x) & 1) ^ nx and ((bit_word >> y) & 1) ^ ny)
    literal = {key: [coherent(word, rows) for word in range(256)]
               for key, rows in trimmed.items()}
    for word in range(256):
        before = sum(abs(4*coherent(word,rows)-rows.total()) for rows in old.values())
        after = sum(abs(4*literal[k][word]-rows.total()) for k,rows in trimmed.items())
        assert after <= before + 3*lost
    patterns = binomials = 0
    for split in product((0,1,2), repeat=3):
        # The first three names use arbitrary two-copy banks, covering all
        # binary bank pairs through their three possible marginals.
        p = list(split) + [2*(j%2) for j in range(3,8)]
        weights = [1]
        for ones in p:
            weights = [w*(2-ones) for w in weights]+[w*ones for w in weights]
        for k, rows in trimmed.items():
            if not rows.total():
                continue
            independent = sum(w*(2-p[x] if nx else p[x])*(2-p[y] if ny else p[y])
                              for (x,nx,y,ny),w in rows.items())
            avg = sum(w * c for w,c in zip(weights,literal[k]))
            assert 64*independent == avg
            assert abs(4*avg-256*rows.total()) <= sum(
                w*abs(4*c-rows.total()) for w,c in zip(weights,literal[k]))
        for v in {v for v,s in old if trimmed[v,s].total()}:
            probs = [F(sum(w*c for w,c in zip(weights,literal[v,s])),
                       256*trimmed[v,s].total()) for s in (0,1)]
            for a,b in ((1,3),(2,3),(2,10),(3,2)):
                quarter = F(1,4)
                movement = abs(price(a,b,*probs) - price(a,b,quarter,quarter))
                assert movement <= (a*abs(probs[0]-quarter)+b*abs(probs[1]-quarter))/(a+b)
                binomials += 1
        patterns += 1
    quarter = F(1,4)
    gap = price(2,10,quarter,quarter) - sum(price(2,10,p,p) for p in (F(1,8),F(3,8)))/2
    assert gap == F(109241795, 412316860416)
    return patterns, binomials


if __name__ == "__main__":
    fourier, nonfolded = literal_kernels()
    rows, proper, honest = proper_source_pairs()
    patterns, binomials = clone_and_deletion()
    print(f"{fourier:,} unrestricted left-test expansions; {nonfolded:,} strict advantages over folded tests.")
    print(f"{rows:,} literal involutions ({proper:,} proper), {honest:,} honest partner-clause checks.")
    print(f"{patterns:,} split-bank patterns, {binomials:,} asymmetric binomial couplings and 256 deletion checks.")
