"""Test the projection menus, full noiseless kernel and noisy phase estimate on true domains."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from random import Random


def projection(label, coordinates):
    return sum(((corner >> site) & 1) << j
               for j, (corner, site) in enumerate(zip(label, coordinates, strict=True)))


def fiber(domain, coordinates, bits):
    return sum(1 << j for j, label in enumerate(domain)
               if projection(label, coordinates) == bits)


def independent(rows):
    pivots = {}
    for word in rows:
        while word:
            bit = word.bit_length() - 1
            if bit not in pivots:
                pivots[bit] = word
                break
            word ^= pivots[bit]
    return tuple(pivots.values())


def domain_from(holes):
    return tuple(product(*(tuple(x for x in range(8) if x != h) for h in holes)))


def minimal_menus(holes):
    domain = domain_from(holes)
    u = len(holes)
    axes = tuple(product(range(3), repeat=u))
    tables = {axis: [fiber(domain, axis, b) for b in range(1 << u)] for axis in axes}
    one = (1 << len(domain)) - 1
    counts = Counter()
    for j, y in enumerate(domain):
        point = 1 << j
        choices = [(axis, tables[axis][projection(y, axis)]) for axis in axes]
        assert all(forced != point for _, forced in choices)
        found = False
        for (a, first), (b, second) in combinations(choices, 2):
            common = first & second
            if common == point:
                found = True
            else:
                # A different dictator agrees in every left bit used by either question.
                witness = domain[((common ^ point) & -(common ^ point)).bit_length()-1]
                assert witness != y
                assert all(projection(witness, axis) == projection(y, axis) for axis in (a, b))
            counts["two-arm comparisons"] += 1
        needed = 2 if found else 3
        assert needed == (2 if all((v ^ h).bit_count() == 1 for v, h in zip(y, holes)) else 3)
        intersection = one
        for site in range(3):
            axis = (site,) * u
            intersection &= tables[axis][projection(y, axis)]
        assert intersection == point
        deltas = [mask for axis, masks in tables.items() for b, mask in enumerate(masks)
                  if b != projection(y, axis)]
        assert len(independent(deltas)) == 4**u-1
        assert len(independent([*deltas, one])) == 4**u
        counts["target labels"] += 1
        counts[f"targets needing {needed}"] += 1
    return counts


def parity(mask):
    return mask.bit_count() & 1


def subsets(mask):
    part = mask
    while True:
        yield part
        if not part:
            break
        part = (part-1) & mask


def mask_controls():
    domain = domain_from((0,))
    width = len(domain)
    size = 1 << width
    one = size - 1
    target = domain.index((7,))
    ybit = 1 << target
    optionals = [one ^ fiber(domain, (a,), 1) for a in range(3)]
    # y=111. Each coordinate arm sees precisely two of these three wrong labels in O.
    wrong = sum(1 << domain.index((v,)) for v in (1, 2, 4))
    assert all((wrong & mask).bit_count() == 2 for mask in optionals)
    directions = independent(optionals + [one])
    assert len(directions) == 4
    translations = {0}
    for d in directions:
        translations |= {t ^ d for t in translations}
    reps = [min(g ^ t for t in translations) for g in range(size)]
    names = {name: i for i, name in enumerate(sorted(set(reps)))}
    assert len(names) == 8
    counts = Counter()
    for free_bits in range(1 << len(names)):
        word = [((free_bits >> names[reps[g]]) & 1) ^ parity(g & ybit) for g in range(size)]
        assert all(word[g] != word[g ^ one] for g in range(size))
        for mask in optionals:
            assert all(word[g] == word[g ^ mask] for g in range(size))
            counts["noiseless literal comparisons"] += size
        counts["complete noiseless words"] += 1

    rng = Random(6991730)
    words = [[parity(g & support) for g in range(size)] for support in range(size) if parity(support)]
    for _ in range(32):
        half = [rng.randrange(2) for _ in range(size//2)]
        words.append(half + [1-b for b in reversed(half)])
    rates = ((Fraction(1, 8), Fraction(1, 4)), (Fraction(1, 32), Fraction(3, 4)))
    kappa = sum(w*2*e*(1-e) for e, w in rates)
    for word in words:
        # Compare direct translations on the mask cube with genuine optional erasures.
        a = [bit ^ parity(g & ybit) for g, bit in enumerate(word)]
        assert all(a[g] == a[g ^ one] for g in range(size))
        different = [sum(a[g] != a[g ^ t] for g in range(size)) for t in range(size)]
        errors = []
        resamples = []
        for mask in optionals:
            k = mask.bit_count()
            heat = Fraction(sum(different[t] for t in subsets(mask)), size*(1 << k))
            noise = sum(w*sum(Fraction(different[t], size)*(1-e)**t.bit_count()
                              * e**(k-t.bit_count()) for t in subsets(mask)) for e, w in rates)
            assert noise >= 2*kappa*heat
            if word == [parity(g & wrong) for g in range(size)]:
                assert heat == Fraction(1, 2) and noise == kappa
            resamples.append(heat)
            errors.append(noise)
            counts["optional-noise energies"] += 1
        p = Fraction(min(sum(a), size-sum(a)), size)
        conditioned = Fraction(sum(different[t] for t in subsets(one ^ ybit)), size*(size//2))
        assert conditioned == 2*p*(1-p)
        assert conditioned <= sum(resamples) <= sum(errors)/(2*kappa)
        counts["three-resampling paths"] += 1
    moves = Counter({0: 1})
    for mask in optionals:
        nxt = Counter()
        for s, weight in moves.items():
            for t in subsets(mask):
                nxt[s ^ t] += weight
        moves = nxt
    assert set(moves) == set(subsets(one ^ ybit)) and len(set(moves.values())) == 1
    return counts


def exact_budget():
    delta = Fraction(1, 2**25)
    prev = None
    for u in range(4, 10):
        rho = delta**2/(64*175**u)
        xi = 5**u * (delta**(3**u) + 2*rho/(1-rho))
        kappa_low = 2*(1-delta)*delta**2
        worst = 3*3**u*xi/kappa_low
        assert worst < Fraction(26, 10**7) and (prev is None or worst < prev)
        prev = worst
    assert Fraction(101, 100)*(Fraction(5, 64) + Fraction(26, 10**7)) < Fraction(3, 32)


if __name__ == "__main__":
    totals = Counter()
    for holes in [(h,) for h in range(8)] + list(product(range(8), repeat=2)) + [(7, 4, 1)]:
        totals.update(minimal_menus(holes))
    totals.update(mask_controls())
    exact_budget()
    print(dict(sorted(totals.items())))
