"""Proper degree-five old formulas with two nonlocal permutations on a positive-density core."""

from dataclasses import dataclass
from random import Random

from connected_five_clause_folded_sat_fixture import encode_frames, old_chain, path_frames
from matching_weighted_expander_interiors import generators


def stub_permutations(side):
    """A rotation and an involution on eight stubs per vertex of the MGG square."""
    if type(side) is not int or side < 1:
        raise ValueError("expected a positive grid side")
    count = 8*side**2
    rotation = tuple(8*(v//8) + (v%8+1)%8 for v in range(count))
    matching = [-1]*count
    for j, permutation in enumerate(generators(side)):
        for i, neighbor in enumerate(permutation):
            a, b = 8*i+j, 8*neighbor+4+j
            matching[a], matching[b] = b, a
    return rotation, tuple(matching)


@dataclass
class ExchangedSource:
    rows: tuple
    original: tuple
    witness: dict
    active: tuple
    permutations: tuple
    changed: frozenset


def exchanged_source(side, spacing, *, old_gauge=None, swap_both=False):
    if type(spacing) is not int or spacing < 2:
        raise ValueError("separate consecutive active cores by at least two path steps")
    permutations = stub_permutations(side)
    active = tuple(i*spacing for i in range(len(permutations[0])))
    cores = spacing*len(active)
    before = old_chain(cores)
    rows = list(before)
    for j, (permutation, other_permutation) in enumerate(zip(permutations, reversed(permutations)), 3):
        for r,i in enumerate(active):
            index = 5*i+j
            a, b, c = rows[index]
            dest = active[permutation[r]]
            if swap_both:
                other = active[other_permutation[r]]
                b = (1 if b > 0 else -1)*(3*other+2)
            rows[index] = a, b, (1 if c > 0 else -1)*(3*dest+3)
    rng = Random(old_gauge)
    switches = set() if old_gauge is None else {v for v in range(1, 3*cores+1) if rng.getrandbits(1)}
    def signed(sequence):
        return tuple(tuple(-v if abs(v) in switches else v for v in row) for row in sequence)
    return ExchangedSource(signed(rows), signed(before), {v: int(v not in switches) for v in range(1, 3*cores+1)},
                           active, permutations, frozenset(5*i+j for i in active for j in (3, 4)))


def exchange_inventory(source, *, subset=None, heavy=192, seed=9053, opposed=True):
    """Keep genuine link stars, two possible opposed stars and their signed complements.

    Each selected pure clause receives one heavy local comparison packet. Each included
    nonlocal clause links the two pure endpoint charts using the actual shared variable.
    """
    if type(heavy) is not int or heavy < 1:
        raise ValueError("expected a positive local multiplicity")
    selected = set(range(len(source.active))) if subset is None else set(subset)
    if not selected or not selected <= set(range(len(source.active))):
        raise ValueError("expected active stub indices")
    active_homes = {source.active[r] for r in selected}
    first = source.active[min(selected)]
    shift = len(source.witness)
    frozen = tuple((1 if v > 0 else -1)*(shift+abs(v)) for v in source.rows[5*first+2])
    proto = []
    def append_link(pure, other, weight, add_opposed=False):
        frames = path_frames((source.rows[pure], source.rows[other]), frozen, weight, add_opposed)
        for frame, times in frames:
            proto.append(([(((pure, other)[label], table, copy), sign)
                           for (label, table, copy),sign in frame], times))
    for r in sorted(selected):
        i = source.active[r]
        append_link(5*i+2, 5*i, heavy, opposed and i == first)
        for j in (3, 4):
            chart = 5*i+j
            homes = dict.fromkeys((abs(v)-1)//3 for v in source.rows[chart])
            if all(home in active_homes for home in homes):
                for home in homes:
                    append_link(5*home+2, chart, 1)
    return encode_frames(proto, seed)
