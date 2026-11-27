"""Exact checks for selecting and correcting literal signs on one abelian table."""
from fractions import Fraction
from itertools import product
from random import Random

from decoding_even_latin_clause_phases import Group, distance, trial
from partially_pinned_latin_parities import candidates


def indices(group, i, j):
    return i, group.n + j, 2 * group.n + group.add[i][j]


def words(cell):
    return [(cell >> k) & 1 for k in range(3)]


def local_bits(word, sites):
    return sum(((word >> v) & 1) << k for k, v in enumerate(sites))


def received(group, corners, h):
    sums = [0] * (3 * group.n)
    for i, j in product(group.sites, repeat=2):
        for v, b in zip(indices(group, i, j), words(corners[i][j])):
            sums[v] += 1 - 2 * b
    pins = {v: int(value > 0) for v, value in enumerate(sums) if abs(value) > h}
    table = []
    for i in group.sites:
        row = []
        for j in group.sites:
            sites = indices(group, i, j)
            parity = (corners[i][j].bit_count() + 1) % 2
            if all(v in pins for v in sites):
                parity = sum(pins[v] for v in sites) % 2
            row.append(parity)
        table.append(row)
    return pins, table


def factor_words(group, table):
    pivots = {}
    for i, j in product(group.sites, repeat=2):
        row = sum(1 << v for v in indices(group, i, j))
        rhs = table[i][j]
        while row:
            top = row.bit_length() - 1
            if top not in pivots:
                pivots[top] = row, rhs
                break
            other, other_rhs = pivots[top]
            row, rhs = row ^ other, rhs ^ other_rhs
        if not row and rhs:
            return []
    result = [0]
    for k in range(3 * group.n):
        if k in pivots:
            row, rhs = pivots[k]
            result = [x | ((((x & row).bit_count() ^ rhs) & 1) << k) for x in result]
        else:
            result += [x | (1 << k) for x in result]
    return result


def correct(group, corners, pins, word):
    for site, bit in pins.items():
        word = (word & ~(1 << site)) | (bit << site)
    ones = [0] * (3 * group.n)
    for i, j in product(group.sites, repeat=2):
        sites = indices(group, i, j)
        wrong = (local_bits(word, sites).bit_count() + corners[i][j].bit_count() + 1) % 2
        for v in sites:
            ones[v] += ((word >> v) & 1) ^ wrong
    return sum(pins.get(i, int(2 * c > group.n)) << i for i, c in enumerate(ones))


def exact_planting(group, plant):
    result = []
    for i in group.sites:
        layer_i, x, y, r = group.coords[i]
        line = []
        for j in group.sites:
            layer_j, a, b, s = group.coords[j]
            local = local_bits(plant, indices(group, i, j))
            mismatch = layer_i == layer_j == 0
            relative_parity = 1 - int(mismatch)
            options = [local ^ delta for delta in range(1, 8) if delta.bit_count() % 2 == relative_parity]
            # Both colors are uniformly distributed on each row, column and sum line
            # inside each layer pair. The two-bit multiplier is multiplication by
            # a primitive field element of F4.
            color = (r + 2 * s) % 3 if mismatch else 2 * (x ^ b) + (y ^ a ^ b)
            line.append(options[color])
        result.append(line)
    return result


def check_hybrid():
    group = Group((2, 2, 2, 3))
    n = group.n
    plant = Random(17297).getrandbits(3 * n)
    corners = exact_planting(group, plant)
    true_parities = [[local_bits(plant, indices(group, i, j)).bit_count() % 2 for j in group.sites]
                     for i in group.sites]
    pins, clean = received(group, corners, Fraction(n, 50))
    assert len(pins) == 3 * n // 2 and clean == true_parities
    assert all(bit == (plant >> site) & 1 for site, bit in pins.items())
    factors = factor_words(group, clean)
    assert plant in factors and len(factors) == 4 * 8
    assert any(correct(group, corners, pins, w) == plant for w in factors)
    # Corrupt a parity on a boundary cell while preserving the plant and the pins.
    for j in group.sites:
        i = n - 1
        corner = corners[i][j]
        local = local_bits(plant, indices(group, i, j))
        edited = [row[:] for row in corners]
        for alt in range(8):
            if alt == local or not (alt.bit_count() ^ corner.bit_count()) & 1:
                continue
            edited[i][j] = alt
            new_pins, noisy = received(group, edited, 2)
            if new_pins != pins or distance(noisy, clean) != 1:
                continue
            candidate = trial(group, noisy, 0)
            if candidate is None or candidate[1] != clean:
                continue
            assert any(correct(group, edited, pins, w) == plant for w in factor_words(group, candidate[1]))
            raw = [[(f.bit_count() + 1) % 2 for f in row] for row in edited]
            part_pins = [{site % n: val for site, val in pins.items() if site // n == part}
                         for part in range(3)]
            target = tuple(tuple((plant >> (part * n + i)) & 1 for i in group.sites) for part in range(3))
            assert target in candidates(group.add, raw, part_pins)
            return len(factors)
    raise AssertionError("missing one-cell repair")


def check_local():
    count = 0
    for planted, parity in product(range(8), range(2)):
        excluding = [f for f in range(8) if f.bit_count() % 2 != parity and f != planted]
        wrong = planted.bit_count() % 2 != parity
        for i in range(3):
            spin = 1 - 2 * ((planted >> i) & 1)
            mean = Fraction(sum(1 - 2 * ((f >> i) & 1) for f in excluding), len(excluding))
            assert mean == -Fraction(spin * wrong, 3)
            count += 1
    return count


def check_adversary():
    q = 17
    group = Group((q,))
    corners = [[4 if (i + 2 * j) % q >= q // 4 else 3 for j in group.sites] for i in group.sites]
    pins, _ = received(group, corners, Fraction(q, 50))
    assert len(pins) == 3 * q
    word = sum(b << site for site, b in pins.items())
    lost = sum(local_bits(word, indices(group, i, j)) == corners[i][j] for i, j in product(group.sites, repeat=2))
    assert lost == q * (q // 4) and all(f for row in corners for f in row)
    return lost


if __name__ == "__main__":
    print("Exact local first moments:", check_local())
    print("Candidate sign alignments on the 576-clause clean and edited images:", check_hybrid())
    print("Adversarial failures at irrevocable marks:", check_adversary())
