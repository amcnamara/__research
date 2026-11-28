"""Check linear-hash charts on a diagonal orientation law with rational weights."""

from fractions import Fraction
from itertools import product
from math import isqrt, prod


def hash_word(rows, word):
    return sum(((word & row).bit_count() % 2) << j for j, row in enumerate(rows))


def costs(magnitudes, labels, bins):
    # Cubic target weights make both normalized target and escort rational.
    z = sum(a**3 for a in magnitudes)
    w = sum(a*a for a in magnitudes)
    loads = [0]*bins
    for a, label in zip(magnitudes, labels):
        loads[label] += a*a
    cost = Fraction()
    for a, label in zip(magnitudes, labels):
        if a == 0:
            continue
        target = Fraction(a**3, z)
        bin_mass = Fraction(loads[label], w)
        within = Fraction(a*a, loads[label])
        cost += target**2 / (bin_mass * within**2)
    collision = Fraction(sum(x*x for x in loads), w*w)
    single = Fraction(w**3, z*z)
    assert cost == single*collision

    # Optimal weights for these fixed bins have cost (sum load^(3/2))²/z².
    nonempty = [x for x in loads if x]
    if min(nonempty) == max(nonempty):
        optimum = Fraction(len(nonempty)**2 * nonempty[0]**3, z*z)
        assert optimum == cost
    else:
        scale = 1 << 48
        floor_roots = [isqrt(x * scale**2) for x in loads]
        low = sum(x*t for x, t in zip(loads, floor_roots))
        high = low + w
        assert single / bins < Fraction(low*low, (scale*z)**2)
        assert Fraction(high*high, (scale*z)**2) < cost
    return collision


def check_means(collisions, atom_collision, pair_collision, bins):
    count = len(collisions)
    mean = atom_collision + (1 - atom_collision)*pair_collision
    assert sum(collisions) == count*mean
    excesses = [bins*c - 1 for c in collisions]
    assert min(excesses) >= 0
    for tolerance in (Fraction(1, 8), Fraction(1, 2), 1, 2):
        bad = sum(x >= tolerance for x in excesses)
        assert Fraction(bad, count)*tolerance <= bins*mean - 1


def check_case(magnitudes, bits):
    n = len(magnitudes)
    bins = 1 << bits
    w = sum(a*a for a in magnitudes)
    atom_collision = Fraction(sum(a**4 for a in magnitudes), w*w)
    max_target = Fraction(max(magnitudes)**3, sum(a**3 for a in magnitudes))
    assert atom_collision <= Fraction(max(magnitudes)**2, w) <= max_target
    collisions, full = [], []
    for rows in product(range(n), repeat=bits):
        labels = [hash_word(rows, word) for word in range(n)]
        collision = costs(magnitudes, labels, bins)
        collisions.append(collision)
        if len(set(labels)) == bins:
            full.append(collision)
            if len(set(magnitudes)) == 1:
                assert collision == Fraction(1, bins)
    all_pair = Fraction(1, bins)
    full_pair = Fraction(n//bins - 1, n - 1)
    assert len(full) == prod(n - (1 << j) for j in range(bits))
    check_means(collisions, atom_collision, all_pair, bins)
    check_means(full, atom_collision, full_pair, bins)
    assert bins*(atom_collision + (1-atom_collision)*full_pair) - 1 == (
        (bins - 1)*(n*atom_collision - 1)/(n - 1)
    )
    return len(collisions), len(full)


def main():
    cases = [(1, 1, 1, 1), (1, 4, 0, 2), (3, 1, 5, 2, 4, 0, 3, 1),
             (1,)*8, tuple(1 + (i*i + 3*i) % 7 for i in range(16))]
    total = full = ensembles = 0
    for magnitudes in cases:
        for bits in range(min(3, len(magnitudes).bit_length()-1) + 1):
            hashes, surjections = check_case(magnitudes, bits)
            total += hashes
            full += surjections
            ensembles += 2
    print(f"{total:,} linear hash menus, including {full:,} surjections.")
    print(f"{ensembles} exact collision means and {4 * ensembles} relative tail checks.")


if __name__ == "__main__":
    main()
