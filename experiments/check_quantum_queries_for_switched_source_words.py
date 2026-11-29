"""Exact XOR-oracle controls for generating words from the signs of switched clauses."""

from collections import defaultdict
from fractions import Fraction
from itertools import combinations, product
from math import prod
from random import Random

from raw_bit_degree_for_independent_or_clauses import walsh_transform


ROWS = ((0, 1, 2), (2, 3, 4), (4, 5, 6), (0, 3, 6))
BASE = (5, 2, 6, 1)
N = 7
SIZE = 1 << N


def character(mask, word):
    return 1-2*((mask & word).bit_count() % 2)


def corner(row, switch):
    return BASE[row] ^ sum(((switch >> v) & 1) << i for i, v in enumerate(ROWS[row]))


def embedding(row, mask):
    return sum(1 << v for i, v in enumerate(ROWS[row]) if mask >> i & 1)


def covers(t):
    """A representative path for each frequency, with trivial queries as padding."""
    previous = {0: ()}
    for _ in range(t):
        following = {}
        for old, path in previous.items():
            for row, mask in product(range(len(ROWS)), range(8)):
                following.setdefault(old ^ embedding(row, mask), (*path, (row, mask)))
        previous = following
    direct = set()
    for r in range(min(t, len(ROWS))+1):
        for rows in combinations(range(len(ROWS)), r):
            union = set(v for row in rows for v in ROWS[row])
            direct.update(s for s in range(SIZE) if all(not (s >> v & 1) or v in union for v in range(N)))
    assert previous.keys() == direct
    return previous


def synthesis():
    # The answer is an actual XOR register. Every local character is its eigenstate.
    for c, mask, z in product(range(8), repeat=3):
        assert character(mask, z ^ c) == character(mask, z)*character(mask, c)
    assert embedding(0, 4) == embedding(1, 1) and embedding(1, 4) == embedding(2, 1)
    rng = Random(9741)
    atoms = phases = 0
    sizes = []
    for t in range(4):
        paths = covers(t)
        sizes.append(len(paths))
        coeff = [rng.choice((-3, -2, 1, 2, 4)) if s in paths else 0 for s in range(SIZE)]
        residual = walsh_transform(coeff)
        norm = SIZE*sum(a*a for a in coeff)
        for w in range(SIZE):
            moved = [0]*SIZE
            for s, path in paths.items():
                sign = prod(character(mask, corner(row, w))*character(mask, BASE[row])
                            for row, mask in path)
                assert sign == character(s, w)
                moved[s] = coeff[s]*sign
                phases += 1
            measured = walsh_transform(moved)
            assert sum(a*a for a in measured) == norm
            assert measured == [residual[x ^ w] for x in range(SIZE)]
            atoms += SIZE
    return sizes, phases, atoms


def hadamard(state, bit):
    for i in range(len(state)):
        if not i & bit:
            a, b = state[i], state[i | bit]
            state[i], state[i | bit] = a+b, a-b


def interfering():
    """Two XOR queries, answer-dependent second address, then interfering readout."""
    table = []
    conditional_mass = [0]*SIZE
    for w in range(SIZE):
        state = [0]*(2*SIZE)  # seven reported bits and one retained workspace bit
        state[0] = 1
        for i in (0, 1, 5, 6, 7):
            hadamard(state, 1 << i)

        def query(values):
            return [values[z ^ (corner(z & 3, w) << 2)] for z in range(len(values))]

        state = query(state)
        # Route one answer bit into the address; an unrelated flag controls a phase.
        state = [a*character((z >> 7) & 1, z >> 3) for z, a in enumerate(state)]
        state = [state[z ^ ((z >> 4) & 1)] for z in range(len(state))]
        for i in (0, 1, 2, 3, 4):
            hadamard(state, 1 << i)
        state = query(state)
        for i in (0, 2, 4, 5, 7):
            hadamard(state, 1 << i)
        assert sum(a*a for a in state) == 1 << 15
        table.append(state)
        for z, a in enumerate(state):
            conditional_mass[(z % SIZE) ^ w] += a*a

    allowed, one = covers(2), covers(1)
    mixture = [0]*SIZE
    two_only = nonempty = 0
    for z, amplitudes in enumerate(zip(*table)):
        coefficients = walsh_transform(amplitudes)
        support = {s for s, a in enumerate(coefficients) if a}
        assert support <= allowed.keys()
        two_only += bool(support - one.keys())
        nonempty += bool(support)
        shifted = [a*character(s, z % SIZE) for s, a in enumerate(coefficients)]
        atom_amplitudes = walsh_transform(shifted)
        assert sum(a*a for a in atom_amplitudes) == SIZE*sum(a*a for a in coefficients)
        for e, a in enumerate(atom_amplitudes):
            mixture[e] += a*a
    assert two_only > 0 and len(set(conditional_mass)) > 1
    assert mixture == [v*SIZE**2 for v in conditional_mass]
    assert sum(conditional_mass) == SIZE*(1 << 15)
    return len(table)*len(table[0]), nonempty, two_only, len(mixture)


def local_modes():
    # Modes after 1 and 1-8I are mutually orthogonal contrasts on nonzero corners.
    modes = [(1,)*8, (-7, 1, 1, 1, 1, 1, 1, 1)]
    for j in range(1, 7):
        modes.append(tuple(int(1 <= x <= j)-j*(x == j+1) for x in range(8)))
    assert all(sum(a*b for a, b in zip(left, right)) == 0 for left, right in combinations(modes, 2))
    return modes


def labeled_failures():
    rng = Random(1928)
    modes = local_modes()
    transforms = [[Fraction(sum(character(mask, x)*row[x] for x in range(8)), sum(a*a for a in row))
                   for row in modes] for mask in range(8)]
    atoms = strictly_internal = 0
    for n in (1, 2, 3):
        words = list(product(range(8), repeat=n))
        for t in range(n+1):
            eligible = [s for s in words if sum(bool(mask) for mask in s) <= t]
            terms = {s: rng.choice((-3, -1, 2, 4)) for s in rng.sample(eligible, min(19, len(eligible)))}
            raw = defaultdict(int)
            for x in words:
                amplitude = sum(a*prod(character(mask, v) for mask, v in zip(s, x)) for s, a in terms.items())
                raw[tuple(int(v == 0) for v in x)] += amplitude**2
            pieces = defaultdict(list)
            for labels in words:
                if sum(bool(v) for v in labels) > t:
                    continue
                coeff = sum(a*prod(transforms[mask][j] for mask, j in zip(s, labels))
                            for s, a in terms.items())
                if coeff:
                    internal = tuple((i, j) for i, j in enumerate(labels) if j >= 2)
                    radial = tuple(i for i, j in enumerate(labels) if j == 1)
                    assert len(internal)+len(radial) <= t
                    pieces[internal].append((coeff, radial))
            for flags in product((0, 1), repeat=n):
                weight = Fraction(0)
                for internal, polynomial in pieces.items():
                    if any(flags[i] for i, _ in internal):
                        continue
                    conditional_norm = prod(Fraction(sum(a*a for a in modes[j]), 7) for _, j in internal)
                    amplitude = sum(c*prod(1-8*flags[i] for i in radial) for c, radial in polynomial)
                    weight += conditional_norm*amplitude**2
                    strictly_internal += int(bool(internal) and amplitude != 0)
                assert weight*7**(n-sum(flags)) == raw[flags]
                atoms += 1
            if n >= 2 and t == n:
                assert any(raw[f] != raw[f[::-1]] for f in raw)
    return atoms, strictly_internal


if __name__ == "__main__":
    print("Walsh cover sizes, oracle phases and normalized output atoms", synthesis())
    print("Interfering query amplitudes, surviving branches, two-query branches and mixture atoms", interfering())
    print("Exact labeled failure atoms and nonzero internal-mode contributions", labeled_failures())
