"""Retained pin cubes, finite restriction prices, and a genuinely merging parity-path proof."""

from dataclasses import dataclass
from fractions import Fraction
from itertools import product
from math import comb


@dataclass(frozen=True)
class Cube:
    mask: int = 0
    bits: int = 0

    def __post_init__(self):
        if self.mask < 0 or self.bits < 0 or self.bits & ~self.mask:
            raise ValueError("invalid assignment cube")

    def pin(self, site, value):
        bit = 1 << site
        if self.mask & bit and (self.bits >> site) & 1 != value:
            return None
        return Cube(self.mask | bit, self.bits | (value << site))

    def implies(self, other):
        return not (other.mask & ~self.mask or (self.bits ^ other.bits) & other.mask)

    def accepts(self, word):
        return word & self.mask == self.bits


def project_pins(cube, spin_maps):
    """Use actual physical spin signs and raw unit masks; None denotes an impossible cube."""
    raw = Cube()
    mask = cube.mask
    while mask:
        site = (mask & -mask).bit_length()-1
        mask &= mask-1
        unit, phase = spin_maps[site]
        assert unit.bit_count() <= 1 and phase in (-1, 1)
        bit = ((cube.bits >> site) & 1) ^ (phase == -1)
        if unit:
            raw = raw.pin(unit.bit_length()-1, bit)
            if raw is None:
                return None
        elif bit:
            return None
    return raw


def overlap_price(q, wide, pins, atom_bound):
    """E[theta^|T intersect W|] for an exact-size uniformly random restriction."""
    if not 0 <= wide <= q or not 0 <= pins <= q or not 0 <= atom_bound <= 1:
        raise ValueError("invalid universe, support, restriction size or atom bound")
    count = sum(comb(wide, j)*comb(q-wide, pins-j)*atom_bound**j
                for j in range(max(0, pins-q+wide), min(wide, pins)+1))
    return Fraction(count, comb(q, pins))


@dataclass
class State:
    cube: Cube
    query: int | None
    successors: tuple = ()
    leaf_rows: tuple = ()


def parallel_parity_paths(length, negative=True):
    """Two accumulators xor the same free bit at each layer. Endpoints agree or disagree."""
    if length < 1:
        raise ValueError("positive length required")
    u = list(range(length+1))
    v = [i+length+1 for i in u]
    inputs = list(range(2*length+2, 3*length+2))
    pads = (3*length+2, 3*length+3)
    rows, indices = [], {}
    def exclude(sites, bits):
        row = tuple((i+1)*(-1 if b else 1) for i, b in zip(sites, bits))
        indices[tuple(zip(sites, bits))] = len(rows)
        rows.append(row)
    for i in range(length):
        for path in (u, v):
            for start, step in product(range(2), repeat=2):
                exclude((path[i], inputs[i], path[i+1]), (start, step, 1 ^ start ^ step))
    for pair, pad, wrong_equal in (((u[0], v[0]), pads[0], False),
                                    ((u[-1], v[-1]), pads[1], negative)):
        for a, b in product(range(2), repeat=2):
            if (a == b) == wrong_equal:
                for p in range(2):
                    exclude((*pair, pad), (a, b, p))
    return rows, indices, u, v, inputs, pads


def merging_refutation(length):
    rows, ids, u, v, inputs, pads = parallel_parity_paths(length)
    states = []
    def make(cube, query=None, leaf=()):
        states.append(State(cube, query, leaf_rows=tuple(leaf)))
        return len(states)-1
    def cube_for(pairs):
        c = Cube()
        for name, val in pairs:
            c = c.pin(name, val)
        return c
    def endpoint(cube, a, b, i, pad):
        return make(cube, leaf=[ids[((u[i], a), (v[i], b), (pad, p))] for p in range(2)])
    root = make(Cube(), u[0])
    levels = []
    for i in range(length+1):
        current = []
        for b in (0, 1):
            cube = cube_for(((u[i], b), (v[i], b)))
            current.append(endpoint(cube, b, b, i, pads[1]) if i == length else make(cube, inputs[i]))
        levels.append(current)
    starts = []
    for b in (0, 1):
        begin = Cube().pin(u[0], b)
        node = make(begin, v[0])
        starts.append(node)
        children = [None, None]
        children[b] = levels[0][b]
        children[1-b] = endpoint(begin.pin(v[0], 1-b), b, 1-b, 0, pads[0])
        states[node].successors = tuple(children)
    states[root].successors = tuple(starts)
    for i, bit in enumerate(inputs):
        for b, current in enumerate(levels[i]):
            step_nodes = []
            for step in (0, 1):
                expected = b ^ step
                c = states[current].cube.pin(bit, step)
                first = make(c, u[i+1])
                step_nodes.append(first)
                for j, path in enumerate((u, v)):
                    query = path[i+1]
                    wrong = 1-expected
                    fail = ids[((path[i], b), (bit, step), (query, wrong))]
                    leaf = make(c.pin(query, wrong), leaf=(fail,))
                    c = c.pin(query, expected)
                    onward = make(c, v[i+1]) if j == 0 else levels[i+1][expected]
                    next_ids = [None, None]
                    next_ids[expected], next_ids[wrong] = onward, leaf
                    states[first].successors = tuple(next_ids)
                    first = onward
            states[current].successors = tuple(step_nodes)
    return rows, states, root, levels
