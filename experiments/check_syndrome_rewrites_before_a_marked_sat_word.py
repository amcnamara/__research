"""Literal Walsh tests of coherent quotient moves and the repeated four-site control."""

from fractions import Fraction
from math import comb, isclose, sqrt
from random import Random

from check_sat_loss_at_five_row_junctions import print_native
from gaussian_witnesses_on_signed_ordinary_triples import lift_named_word, loss


def subspaces(size):
    spaces = {frozenset({0})}
    for v in range(1, size):
        spaces |= {space | frozenset(x ^ v for x in space) for space in spaces}
    return spaces


def cosets(space, size):
    return {frozenset(x ^ v for x in space) for v in range(size)}


def spectral_test():
    size = 8
    spaces = subspaces(size)
    masses = [(v + 1) / 36 for v in range(size)]
    rng = Random(1700)
    checked = 0
    for moves in spaces:
        for rows in spaces:
            common = rows & moves
            joint = {r ^ v for r in rows for v in moves}
            for witness in range(size):
                target = [x for x in range(size)
                          if all(((x ^ witness) & r).bit_count() % 2 == 0 for r in rows)]
                aligned = [0.0] * size
                random_state = [0.0] * size
                cap = 0.0
                for sector in cosets(joint, size):
                    r_coset = {min(sector) ^ r for r in rows}
                    amplitude_sum = 0.0
                    for group in cosets(moves, size):
                        if not group <= sector:
                            continue
                        mass = sum(masses[v] for v in group)
                        amplitude_sum += sqrt(mass)
                        for v in group & r_coset:
                            phase = (-1) ** ((v & witness).bit_count() % 2)
                            aligned[v] = phase * sqrt(mass / len(common))
                        raw = {v: rng.uniform(-1, 1) for v in group}
                        scale = sqrt(mass / sum(a*a for a in raw.values()))
                        for v in group:
                            random_state[v] = raw[v] * scale
                    cap += len(common) * amplitude_sum**2 / len(rows)

                def hit(state):
                    return sum(sum(a * (-1)**((v & x).bit_count() % 2)
                                   for v, a in enumerate(state))**2 for x in target) / size

                assert isclose(hit(aligned), cap, abs_tol=1e-12)
                assert hit(random_state) <= cap + 1e-12
                checked += 1
    return checked


def literal_control():
    # The opposite-bank pair uses four shared names. All other slots are
    # distinct within their star and deliberately shared across stars.
    rng = Random(170017)
    rows = []
    stars = 48
    for p in range(61, 61 + stars):
        other = list(range(5, 61))
        rng.shuffle(other)
        names = [1, 2, 3, 4] + other
        signs = [rng.randrange(2) for _ in names]
        signs[3] = signs[0] ^ signs[1] ^ signs[2]
        for i in range(30):
            pos = i == 0 or 2 <= i < 16
            a, b = (names[j] * (-1)**signs[j] for j in (2*i, 2*i+1))
            rows.append((p if pos else -p, a, b))
    for _ in range(10000):
        exterior = {v: rng.randrange(2) for v in range(1, 61)}
        exterior[4] = 1 ^ exterior[1] ^ exterior[2] ^ exterior[3]
        raw = dict(exterior)
        for j in range(stars):
            limits = [0, 0]
            for p, a, b in rows[30*j:30*j+30]:
                if raw[abs(a)] == (a < 0) and raw[abs(b)] == (b < 0):
                    limits[int(p < 0)] += 1
            raw[61+j] = int(limits[1] < limits[0])
        score = loss(rows, raw)
        if 32 * score < 3 * len(rows):
            break
    else:
        raise AssertionError("No passing word on the seeded control")
    counts = []
    for decorated in (False, True):
        _, _, blocks = print_native(rows, decorated)
        printed = [r for block in blocks for r in block]
        physical = lift_named_word(rows, raw, decorated)
        assert loss(printed, physical) == score
        counts.append(len(printed))
    # At most one of the two special rows is vulnerable. Each remaining
    # pair within a bank has critical-bit rate one fourth.
    price = sum(Fraction(comb(14,i)*comb(14,j)*3**(28-i-j),4**28)
                * (2*min(i,j)+min(i+1,j)+min(i,j+1))/4
                for i in range(15) for j in range(15)) / 30
    assert price == Fraction(101106396179596981,1080863910568919040)
    assert price < Fraction(3,32)
    return len(rows), score, counts, float(price)


if __name__ == "__main__":
    print("Quotient/target/character Walsh controls:", spectral_test())
    print("Ordinary rows, true cost, native sizes and conditional mean:", literal_control())
