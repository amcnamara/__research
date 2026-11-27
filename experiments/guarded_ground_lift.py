"""Exact two-channel sampler controls, with rational masses throughout."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import prod


SAME, DIFF = 13, 14  # Length-three path at cut activity two.
PATH_ODDS = F(DIFF, SAME)
PROBE = (4 * PATH_ODDS, F(5))  # Guard zero is opposite the fixed apex.


def loss_old(x, rows):
    """Loss in cut-edge units; bits denoting true share the apex color."""
    total = 0
    for row in rows:
        k = sum(x >> i & 1 for i in row)
        total += 4 - (1 + k) * (3 - k)
    return total


def check_core(rows, expected_sectors):
    n = 1 + max(max(row) for row in rows)
    words = 1 << n
    K = (n + 8) * 27
    U = PATH_ODDS ** K
    assert U >= 64 * words
    groups = Counter()
    for x in range(words):
        ell = loss_old(x, rows)
        passing = all(sum(x >> i & 1 for i in row) == 1 for row in rows)
        assert (ell == 0) == passing
        groups[x & 1, ell] += 1
    sectors = tuple(groups[t, 0] for t in (0, 1))
    assert sectors == expected_sectors
    S = sum(sectors)
    raw_weights = {}
    normalizer = forward_mass = backward_mass = F(0)
    for (t, ell), count in groups.items():
        f = PROBE[t]
        target = f / U ** ell
        raw_weights[t, ell] = target
        normalizer += count * target
        if ell == 0:
            sampled = F(64, 65 * S)
            acceptance = f / 5
        else:
            sampled = F(1, 65 * S * words)
            acceptance = 64 * words * U ** (-ell) * f / 5
        assert 0 < acceptance <= 1
        assert sampled * acceptance == F(64, 325 * S) * target
        forward_mass += count * sampled * acceptance
    for (t, ell), count in groups.items():
        returned = (raw_weights[t, ell] / normalizer * 4 / PROBE[t]) if ell == 0 else 0
        if ell == 0:
            assert returned == 4 / normalizer
        backward_mass += count * returned
    assert forward_mass == F(64, 325 * S) * normalizer
    assert backward_mass == 4 * S / normalizer
    assert min(forward_mass, backward_mass) >= F(256, 325)
    return words, sectors


def check_paths():
    """All physical words for one unamplified tetrahedron and marked gadget."""
    length = 3
    path_law = {}
    for left, right in product((0, 1), repeat=2):
        table = []
        for middle in product((0, 1), repeat=length - 1):
            bits = (left, *middle, right)
            table.append(2 ** sum(a != b for a, b in zip(bits, bits[1:])))
        assert sum(table) == (SAME if left == right else DIFF)
        path_law[left, right] = table

    # Fixed apex is first; the first old vertex is the guard.
    pairs = [*combinations(range(4), 2), (0, 1)]
    sectors = Counter()
    words_checked = 0
    for old in product((0, 1), repeat=3):
        ext = (0, *old)
        laws = [path_law[ext[u], ext[v]] for u, v in pairs]
        partitions = prod(map(sum, laws))
        base = prod(SAME if ext[u] == ext[v] else DIFF for u, v in pairs[:-1])
        for y in (0, 1):
            short = 2 ** ((y != 0) + (y != old[0]))
            microscopic = sum(prod(w) * short for w in product(*laws))
            words_checked += 4 ** len(pairs)
            assert microscopic == partitions * short
            sectors[old, y] = microscopic
        assert sum(sectors[old, y] for y in (0, 1)) == base * SAME * PROBE[1 - old[0]]
        assert F(sectors[old, 0], sectors[old, 0] + sectors[old, 1]) == (F(1, 2) if old[0] else F(1, 5))
    return words_checked


def check_fault_codes():
    """One mandatory bad disk on defective inputs; truth flags are deterministic."""
    d, m, M, A = 3, 4, 2, 32
    U = A ** 4
    good = {0, 3, 6}
    S = len(good)
    shell_scale = (1 + F(M, A * A)) ** (-m)
    masses = Counter()
    proposals = 0
    for x in range(1 << d):
        correct = x in good
        raw_ratio = F(1) if correct else F(1, 64 * 2 ** d)
        input_mass = F(64, 65 * S) * raw_ratio
        h = 0 if correct else 2
        assert correct or A ** h >= 64 * 2 ** d
        defaults = tuple(x >> (j % d) & 1 for j in range(m))
        for code in product((-1, 0, 1), repeat=m):
            proposals += 1
            flagged = {j for j, item in enumerate(code) if item != -1}
            labels = tuple(defaults[j] if item == -1 else item for j, item in enumerate(code))
            actual = {j for j in range(m) if labels[j] != defaults[j]}
            if not correct:
                actual.add(0)
            if flagged != actual:
                continue
            s = len(flagged)
            excess = s + int(not correct and labels[0] != defaults[0])
            assert h <= 2 * s and excess >= s
            # The decoded labels determine the unique passing code for (x,labels).
            assert (x, labels) not in masses
            proposal = input_mass * shell_scale * F(1, A ** (2 * s))
            target = F(PROBE[x & 1], U ** excess)
            acceptance = target * A ** (2 * s) / (5 * raw_ratio)
            assert 0 < acceptance <= 1
            masses[x, labels] = proposal * acceptance
            assert masses[x, labels] == F(64, 325 * S) * shell_scale * target
    assert len(masses) == 2 ** (d + m)
    assert sum(masses.values()) >= F(256, 325) * shell_scale
    # Extra disks do require control of the independent-shell normalization.
    singleton_ratio = (1 + F(1, U)) / (1 + F(M, A * A))
    assert 0 < singleton_ratio < 1
    return proposals, len(masses)


if __name__ == '__main__':
    base = [(2, 3, 4), (2, 4, 5), (2, 5, 3), (0, 1, 3), (1, 6, 7)]
    for rows, expected in ((base, (1, 2)), (base + [(0, 2, 3)], (1, 0))):
        words, sizes = check_core(rows, expected)
        print(f'{words} old words, optimum guard sectors {sizes}, both channel bounds verified')
    print(f'{check_paths()} complete microscopic words checked in the one-clause path-and-probe control')
    proposals, outputs = check_fault_codes()
    print(f'{proposals} fault proposals, {outputs} distinct full valid words, exact accepted weights')
