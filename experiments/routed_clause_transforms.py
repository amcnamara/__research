"""Exact controls for the routed parity-sector estimator and its local obstructions."""

from fractions import Fraction as F
from itertools import product
from math import prod


def sector_controls():
    # Columns a,b are parallel closing edges. The path edges z_i have independent rows.
    checked = 0
    for q, bias in [(F(2), F(5, 4)), (F(578, 353), F(458693, 408068))]:
        for repetition in (1, 3):
            root = q**repetition
            c = root**2
            r = bias**(-repetition)
            table = (F(1), c*r, c*r*r, r**3)
            root_sum = r * (1 + 1/c)
            assert root_sum**2 < 4*r*r and root_sum > 0
            for k in (0, 1):
                assert table[k+2] == root_sum*table[k+1] - r*r*table[k]
            assert table[0]*table[2] != table[1]**2
            # J sends a computational copy word to its complement with these amplitudes.
            for degree in range(3, 9):
                assert r**degree != r**(-degree)
                activity = r**(-degree)
                assert activity**2 * r**degree == r**(-degree)

            for rows in range(2, 6):
                words = list(product(range(2), repeat=rows+2))
                direct = {}
                for word in words:
                    occupancy = tuple(word[0] + word[1] + z for z in word[2:])
                    parity = tuple(k % 2 for k in occupancy)
                    weight = prod(table[k] for k in occupancy)
                    marked = word[0]
                    direct[parity, marked] = direct.get((parity, marked), 0) + weight
                masses = [0, 0]
                retained = [0, 0]
                for parity in product(range(2), repeat=rows):
                    powers = [r/root if bit else r*root for bit in parity]
                    act = [prod(powers), prod(powers), *powers]
                    # Baseline x_0=(0,0,p); invert activities on its selected path edges.
                    prefactor = root**(3*sum(parity)) * prod(
                        weight for bit, weight in zip(parity, powers) if bit
                    )
                    path = prod(1/weight if bit else weight for bit, weight in zip(parity, powers))
                    # The four even subgraphs have closing-edge sets {}, {a,b}, {a}, {b}.
                    shifted = [1 + act[1]*path, act[0]*(act[1]+path)]
                    for mark, part in enumerate(shifted):
                        answer = prefactor * part
                        assert answer == direct[parity, mark]
                        masses[mark] += answer
                        if all(parity):
                            retained[mark] += answer
                        checked += 1
                discarded = 1 - sum(retained)/sum(masses)
                assert discarded <= 2**(rows+2)*r
                assert abs(retained[1]/sum(retained)-masses[1]/sum(masses)) <= discarded
    return checked


def stability_controls():
    # Triangles (u,v,s) and (v,w,t) induce the exact three-site path after pinning s,t.
    covariance_checks = 0
    for table in ([125, 400, 320, 64], [125**3, 400**3, 320**3, 64**3]):
        for s, t in product(range(2), repeat=2):
            law = {(u, v, w): table[u+v+s]*table[v+w+t]*2**u*3**v*5**w
                   for u, v, w in product(range(2), repeat=3)}
            for a, b in [(0, 1), (1, 2), (0, 2)]:
                other = 3-a-b
                pins = (0, 1) if b-a == 1 else (None,)
                for pin in pins:
                    joint = [[0, 0], [0, 0]]
                    for word, weight in law.items():
                        if pin is None or word[other] == pin:
                            joint[word[a]][word[b]] += weight
                    covariance = joint[0][0]*joint[1][1] - joint[0][1]*joint[1][0]
                    assert (covariance > 0) if pin is None else (covariance < 0)
                    covariance_checks += 1
    return covariance_checks


def reduce_vector(x, basis):
    for pivot in sorted(basis, reverse=True):
        if (x >> pivot) & 1:
            x ^= basis[pivot]
    return x


def fano_control():
    rows = [row for i in range(3) for row in (
        (i, 3+(i-1) % 3, 7+i), (7+i, 3+i, 6)
    )]
    for s, p in [(3, 10), (7, 13)]:
        w, y = p+1, p+2
        rows.extend([(p, s, w), (p, w, y), (p, y, s)])
    masks = [sum(1 << x for x in row) for row in rows]
    words = [v for v in range(1 << 16) if all((mask & v).bit_count() == 1 for mask in masks)]
    assert words == [71 + (1 << 10) + (1 << 13)]
    columns = [sum(1 << j for j, row in enumerate(rows) if i in row) for i in range(16)]
    basis = {}
    for i in [*range(10, 16), 7, 8, 9]:
        reduced = reduce_vector(columns[i], basis)
        assert reduced != 0
        basis[reduced.bit_length()-1] = reduced
    residue = {reduce_vector(column, basis) for column in columns[:7]}
    assert len(residue) == 7 and 0 not in residue
    assert all(a ^ b in residue | {0} for a in residue for b in residue)
    return len(words), len(residue)


if __name__ == "__main__":
    print("exact parity-fiber/marked-sector masses", sector_controls())
    print("conditional pair and summed endpoint covariance signs", stability_controls())
    print("satisfying words and distinct nonzero Fano columns", fano_control())
