"""Compare literal all-A triangle geometry masses with the alternating-run cut."""

from fractions import Fraction as F
from itertools import product
from math import prod
from random import Random

from budgeted_cuts_on_euler_clause_orders import triangle_law
from check_affine_xor_path_evidence import direct_loss
from walls_on_three_frustrated_triangle_laps import class_laps, private_scores


BITS = (0, 1)


def trace(factors):
    a, b, c, d = 1, 0, 0, 1
    for p, q, r, s in factors:
        a, b, c, d = a*p + b*r, a*q + b*s, c*p + d*r, c*q + d*s
    return a + d


def literal_links(law, t):
    links = []
    for transfer in law.transfers:
        packet = transfer.packet
        table = {}
        for x, y, h, k in product(BITS, repeat=4):
            word = dict(zip((*packet.edge, packet.left, packet.right), (x, y, h, k)))
            mass = sum(t**direct_loss(packet.rows, word | dict(zip(packet.helpers, z)))
                       for z in product(BITS, repeat=len(packet.helpers)))
            key = x ^ y, h, k
            assert table.setdefault(key, mass) == mass
        links.append(tuple(tuple(table[b, h, k] for h, k in product(BITS, repeat=2)) for b in BITS))
    return links


def native_mass(law, order, b, t, links):
    # Every admissible record has two core orientations and one free printed
    # core helper per position. Count the common lifts after checking its rows.
    n = len(order)//3
    marks = dict(zip(order, b))
    word = dict.fromkeys(law.core.variables, 0)
    for j in range(n):
        word[2*j+2] = word[2*j+1] ^ marks[3*j]
        word[2*j+3] = word[2*j+2] ^ marks[3*j+1]
        assert word[2*j+3] ^ word[2*j+1] == marks[3*j+2]
    k = direct_loss(law.core_rows, word)
    assert k == len(order) - sum(b)
    return (1 << (len(order)+1)) * t**k * trace(table[bit] for table, bit in zip(links, b))


def field(t, pref, h):
    return 1 if pref is None or pref == h else t


def helper(t, h, k):
    return (1+t)/2 if h == k == 0 else 1


def open_mass(t, prefs):
    values = [field(t, prefs[0], h) for h in BITS]
    for pref in prefs[1:]:
        values = [field(t, pref, k)*sum(x*helper(t, h, k) for h, x in enumerate(values)) for k in BITS]
    return sum(values)


def cycle_mass(t, prefs, cut=()):
    return trace(tuple(field(t, pref, h)*(1 if i in cut else helper(t, h, k))
                       for h, k in product(BITS, repeat=2)) for i, pref in enumerate(prefs))


def check_wall(t, b):
    length = len(b)
    walls = {i for i, bit in enumerate(b) if b[i-1] == bit}
    w = len(walls)
    assert length % 2 == w % 2 == 0
    c = 2 / (1+t)
    prefs = tuple(None if i in walls else 1-bit for i, bit in enumerate(b))
    reference = tuple(1-i%2 for i in range(length))
    full, base = cycle_mass(t, prefs), cycle_mass(t, reference)
    if not walls:
        assert full == base
        return full, 0, False
    cut_edges = {e for i in walls for e in (i, (i-1) % length)}
    cuts = sorted(walls)
    runs = [tuple(j % length for j in range(i+1, k)) for i, k in zip(cuts, cuts[1:]+[cuts[0]+length])]
    runs = [run for run in runs if run]
    odd = sum(len(run) % 2 for run in runs)
    cut = 2**w * prod(open_mass(t, [prefs[j] for j in run]) for run in runs)
    cut_base = (1+t)**w * prod(open_mass(t, [reference[j] for j in run]) for run in runs)
    assert cut == cycle_mass(t, prefs, cut_edges) and cut_base == cycle_mass(t, reference, cut_edges)
    assert c**(w-odd) <= cut/cut_base <= c**(w+odd)
    d = len(cut_edges)
    assert c**-d * cut <= full <= cut and c**-d * cut_base <= base <= cut_base
    ratio = full/base * t**(w//2)
    unit = t**(w//2)
    assert unit*c**(w-odd-d) <= ratio <= unit*c**(w+odd+d)
    assert unit/8**w <= unit/c**(3*w) <= unit/c**(2*w) <= ratio <= unit*c**(4*w) <= unit*16**w
    return full, w, d < 2*w


def main():
    ts = (F(1), F(2, 3), F(1, 16), F(1, 1 << 256))
    even = odd = short = adjacent = 0
    for t in ts:
        c = 2/(1+t)
        for size in range(1, 17):
            phases = [open_mass(t, tuple((j+first)%2 for j in range(size))) for first in BITS]
            if size % 2:
                assert 1/c <= phases[0]/phases[1] <= c
                odd += 1
            else:
                assert phases[0] == phases[1]
                even += 1
        for length in (2, 4, 6):
            for b in product(BITS, repeat=length):
                _, _, touching = check_wall(t, b)
                short += 1
                adjacent += touching

    order = class_laps(4, Random(71))
    length = len(order)
    law = triangle_law(order, ((0, 1),)*length, frustrated=range(4))
    t = ts[-1]
    links = literal_links(law, t)
    records = {}
    for patterns in product(((0, 0, 0), (0, 1, 1), (1, 0, 1), (1, 1, 0)), repeat=4):
        b = tuple(patterns[m//3][m%3] for m in order)
        full, w, _ = check_wall(t, b)
        records[b] = native_mass(law, order, b, t, links)
        assert records[b] == (1 << (2*length+1)) * t**((3*length+w)//2) * full
    reference = tuple(i % 2 for i in range(length))
    assert reference in records and len(records) == 256
    scores, scale = private_scores(order)
    assert sum(records.values()) == sum(scores)*scale
    # For binary heat baths, P(h_i=a | exterior) >= t/(4+t) is equivalent
    # to 4*mass(h) >= t*mass(h flipped at i), checked in both directions.
    floors = 0
    for h, value in enumerate(scores):
        for i in range(length):
            assert 4*t.denominator*value >= t.numerator*scores[h ^ (1 << i)]
            floors += 1
    print(f'{even} even and {odd} odd open runs, {short} cyclic words ({adjacent} with adjacent walls), '
          f'{len(records)} literal cold geometric masses, {len(scores)} collapsed private words, '
          f'{floors} conditional inequalities')


if __name__ == '__main__':
    main()
