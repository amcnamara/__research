"""Exhaust signed balanced stars and condition a three-pivot experiment on adaptive reads."""

from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import comb, prod


def bit(word, position):
    return (word >> position) & 1


def planted_rows(n, plant, hidden):
    """Positive pivot rows precede negative ones. Only the exterior signs are hidden."""
    h = bit(hidden, 0)
    rows = []
    for j in range(2*n):
        m = int(j >= n)
        f = bit(hidden, j+1)
        g = f ^ 1 ^ m ^ h ^ bit(plant, 2*j) ^ bit(plant, 2*j+1)
        names = (1, 2*j+2, 2*j+3)
        rows.append(tuple(-name if sign else name for name, sign in zip(names, (m, f, g))))
    return rows


def literal_score(rows, z, exterior):
    word = (exterior << 1) + z
    return sum(not any(bit(word, abs(lit)-1) ^ (lit < 0) for lit in row) for row in rows)


@lru_cache(None)
def pgf(hist, t):
    return sum(c*t**k for k, c in enumerate(hist))/sum(hist)


def bound(k, t):
    return (1+((1+t)/2)**k)/2


@lru_cache(None)
def mixture(n, world_count, terms):
    """Integer histogram of two equally weighted shifted fair binomials."""
    hist = [0]*(n+1)
    for offset, fair in terms:
        scale, rem = divmod(world_count, 2**(1+fair))
        assert rem == 0
        for j in range(fair+1):
            hist[offset+j] += scale*comb(fair, j)
    return tuple(hist)


def one_star(n):
    plant = 0xB69A & ((1 << (4*n))-1)
    worlds = [planted_rows(n, plant, hidden) for hidden in range(1 << (2*n+1))]
    universe = (1 << len(worlds))-1
    # Each bit position below is one explicit hidden assignment. In particular,
    # each single-read fiber comes from an actual printed literal's polarity.
    fibers = {}
    for j in range(2*n):
        for side in range(2):
            yes = sum(1 << w for w, rows in enumerate(worlds) if rows[j][side+1] < 0)
            fibers[j, side, 0] = universe ^ yes
            fibers[j, side, 1] = yes
    bad = {}
    for j in range(2*n):
        for pair in range(4):
            bad[j, pair] = fibers[j, 0, bit(pair, 0)] & fibers[j, 1, bit(pair, 1)]
    for w, rows in enumerate(worlds):
        for j, row in enumerate(rows):
            h = (row[1] < 0) ^ (row[2] < 0) ^ 1 ^ (j >= n) ^ bit(plant, 2*j) ^ bit(plant, 2*j+1)
            assert h == bit(w, 0) and literal_score(rows, h, plant) == 0

    histograms = literal_scores = 0
    for z in (0, 1):
        active = range(n*z, n*(z+1))
        for trial in range(1 << (2*n)):
            # Inactive exterior bits never enter the loss; every pattern on all
            # active bits is tried for both pivot settings.
            exterior = trial << (2*n*z)
            masks = [universe] + [0]*n
            eligibility = []
            for j in active:
                pair = (exterior >> (2*j)) & 3
                lost = bad[j, pair]
                masks = [(current & ~lost) | (previous & lost)
                         for current, previous in zip(masks, [0]+masks[:-1])]
                eligibility.append(1 ^ z ^ (pair.bit_count() & 1)
                                   ^ bit(plant, 2*j) ^ bit(plant, 2*j+1))
            assert sum(mask.bit_count() for mask in masks) == len(worlds)
            for w, rows in enumerate(worlds):
                actual = literal_score(rows, z, exterior)
                assert (masks[actual] >> w) & 1
            literal_scores += len(worlds)
            for read in (None, *fibers):
                region = universe if read is None else fibers[read]
                terms = []
                for h in (0, 1):
                    fair = eligibility.count(h)
                    offset = 0
                    if read is not None:
                        j, side, answer = read
                        if j in active and eligibility[j-z*n] == h:
                            fair -= 1
                            offset = int(bit(exterior, 2*j+side) == answer)
                    terms.append((offset, fair))
                hist = tuple((region & mask).bit_count() for mask in masks)
                assert hist == mixture(n, region.bit_count(), tuple(terms))
                for t in (Fraction(1, 3), Fraction(3, 4)):
                    assert pgf(hist, t) <= bound(n-int(read is not None), t)
                    if read is None and all(bit(exterior, 2*j+s) == bit(plant, 2*j+s)
                                            for j in active for s in (0, 1)):
                        assert pgf(hist, t) == bound(n, t)
                histograms += 1
    return len(worlds), literal_scores, histograms


def adaptive_reads(rows):
    transcript = []
    def read(pivot, row, side):
        value = int(rows[pivot][row][side+1] < 0)
        transcript.append((pivot, row, side, value))
        return value
    a = read(0, 0, 0)
    if a:
        b = read(1, 2, 1)
    else:
        b = read(0, 0, 1)
    if b:
        c = read(2, 1+a, a)
        if c:
            read(1, 3, 0)
    elif a:
        read(2, 0, 0)
    return tuple(transcript)


def multi_pivot():
    n, pivots, plant = 2, 3, 0xB6
    worlds = [planted_rows(n, plant, i) for i in range(1 << (2*n+1))]
    # All three pivots use the same exterior sites. Their signs are independent.
    groups = defaultdict(list)
    paired = Counter()
    for indices in product(range(len(worlds)), repeat=pivots):
        rows = [worlds[i] for i in indices]
        groups[adaptive_reads(rows)].append(indices)
        targets = []
        for p in range(pivots):
            if p == 2:
                targets.append(1)
            else:
                j = 3*p
                row = rows[p][j]
                targets.append((row[1] < 0) ^ (row[2] < 0) ^ 1 ^ (j >= n)
                               ^ bit(plant, 2*j) ^ bit(plant, 2*j+1))
        paired[sum(literal_score(star, z, plant) for star, z in zip(rows, targets))] += 1
    t = Fraction(2, 5)
    assert tuple(paired[j] for j in range(n+1)) == mixture(n, len(worlds)**pivots, ((0, 0), (0, n)))
    assert pgf(tuple(paired[j] for j in range(n+1)), t) == bound(n, t)
    for transcript, indices in groups.items():
        history = sum(out << j for j, (*_, out) in enumerate(transcript))
        exterior = plant ^ ((history*37) & 255)
        zs = [bit(history, p) for p in range(pivots)]
        local = []
        for p in range(pivots):
            tests = [(j, side, out) for pivot, j, side, out in transcript if pivot == p]
            local.append({i: literal_score(rows, zs[p], exterior) for i, rows in enumerate(worlds)
                          if all((rows[j][side+1] < 0) == out for j, side, out in tests)})
        assert len(indices) == prod(map(len, local))
        loss_hist = Counter()
        for index in indices:
            loss_hist[sum(local[p][i] for p, i in enumerate(index))] += 1
        local_product = prod(sum(t**loss for loss in section.values())/len(section) for section in local)
        measured = pgf(tuple(loss_hist[j] for j in range(n*pivots+1)), t)
        assert measured == local_product
        assert measured**2 <= bound(n, t)**(2*pivots-len(transcript))
    assert len({len(t) for t in groups}) >= 3
    return sum(map(len, groups.values())), len(groups), sorted(paired.items())


if __name__ == "__main__":
    for half_degree in range(1, 5):
        print("half-degree, signings, literal star scores, conditional histograms",
              half_degree, *one_star(half_degree), flush=True)
    print("adaptive joint worlds, transcript fibers and paired-read loss counts", multi_pivot())
