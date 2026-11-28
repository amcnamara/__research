"""Cyclic control for branch-wise rebuilding of the native moment solution."""

from itertools import combinations
from math import prod


def sign(mask, word):
    return (-1) ** ((mask & word).bit_count())


def petersen_rows():
    edges = [(i, (i + 1) % 5) for i in range(5)]
    edges += [(i, i + 5) for i in range(5)]
    edges += [(5 + i, 5 + (i + 2) % 5) for i in range(5)]
    return [sum(1 << j for j, edge in enumerate(edges) if i in edge) for i in range(10)]


def run():
    rows = petersen_rows()
    targets = [-1] + [1] * 9
    sites = range(15)
    short = {0: 1}
    for count in (1, 2):
        for subset in combinations(range(len(rows)), count):
            mask = 0
            for v in subset:
                mask ^= rows[v]
            assert mask not in short
            short[mask] = prod(targets[v] for v in subset)
    moment = lambda mask: short.get(mask, 0)
    for i, j in combinations(sites, 2):
        assert moment((1 << i) ^ (1 << j)) == 0

    # Verify the degree-four functional's PSD by testing the exact signed
    # equivalence classes on all monomials through degree two.
    monomials = [0] + [1 << i for i in sites]
    monomials.extend((1 << i) ^ (1 << j) for i, j in combinations(sites, 2))
    for a in monomials:
        for b in monomials:
            if moment(a ^ b):
                assert all(moment(a ^ c) == moment(a ^ b) * moment(b ^ c)
                           for c in monomials)
    protected = evaluations = 0
    pairs = list(combinations(sites, 2))
    for i in sites:
        pin = 1 << i
        boundary = pin
        for scope in rows:
            if scope & pin:
                boundary |= scope
        for value in (-1, 1):
            linked = []
            for j, k in pairs:
                pair = (1 << j) ^ (1 << k)
                corr = moment(pair) + value * moment(pair ^ pin)
                if pair & ~boundary:
                    assert corr == 0
                    protected += 1
                if corr:
                    assert abs(corr) == 1
                    linked.append((j, k))
                evaluations += 1
            assert len(linked) == 2 and len(set(linked[0] + linked[1])) == 4

    words = range(1 << len(sites))
    assert not any(all(sign(row, x) == v for row, v in zip(rows, targets)) for x in words)
    reoriented = [x for x in words if all(sign(row, x) == 1 for row in rows)]
    assert len(reoriented) == 64
    internal = rows[0]
    boundary = internal
    for scope in rows:
        if scope & internal:
            boundary |= scope
    assert boundary.bit_count() == 9
    # Choose one raw forbidden pattern opposite each preferred parity.
    forbidden = [0] + [scope & -scope for scope in rows[1:]]
    assert all(sign(scope, pattern) == -target
               for scope, pattern, target in zip(rows, forbidden, targets))
    branches = 0
    for atom in {x & internal for x in reoriented} - {forbidden[0]}:
        # Fourier numerator of the original pseudoatom at the pinned star.
        fourier_terms = [s for s in range(internal + 1) if not s & ~internal]
        assert sum(sign(s, atom) * moment(s) for s in fourier_terms) == 0
        branch = [x for x in reoriented if x & internal == atom]
        assert len(branch) == 16
        for x in branch:
            assert all(x & row != pattern for row, pattern in zip(rows, forbidden))
        for i, j in pairs:
            pair = (1 << i) ^ (1 << j)
            if pair & ~boundary:
                assert sum(sign(pair, x) for x in branch) == 0
        branches += 1
    assert branches == 3
    print(f"Petersen parity control: 30 pins, {evaluations} pairs, "
          f"{protected} protected zeros. Three zero-mass passing branches "
          "each admit 16 perfect words after changing one target.")


if __name__ == "__main__":
    run()
