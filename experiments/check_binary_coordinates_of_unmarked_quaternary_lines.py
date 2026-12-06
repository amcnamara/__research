"""Independent small rank, scalar choice, and nonbinary controls for the two-sheet reader."""

from itertools import combinations
from random import Random

from binary_column_base_packing import LinearBasis
from binary_coordinates_of_unmarked_quaternary_lines import (
    binary_sheet_coordinates, coordinates_with_rotations, distinct_planes, rotation_equations,
)


def rank(columns):
    pivots = LinearBasis()
    for j, v in enumerate(columns):
        pivots.insert(v, j)
    return len(pivots.pivots)


def closure_components(columns):
    """Compute connected components using every minimal dependency at these small sizes."""
    sets = [{i} for i in range(len(columns))]
    circuits = []
    for size in range(1, len(columns)+1):
        for chosen in combinations(range(len(columns)), size):
            scope = set(chosen)
            value = 0
            for i in chosen:
                value ^= columns[i]
            if value or any(c <= scope for c in circuits):
                continue
            circuits.append(scope)
            touch = [s for s in sets if s & scope]
            sets = [s for s in sets if not s & scope] + [set.union(*touch)]
    return len(sets)


def check():
    rng = Random(17009)
    cases = selections = measurements = 0
    families = [tuple(i+1 for i in range(7) if mask >> i & 1) for mask in range(1, 128)]
    families.extend(((1, 2, 4, 8, 15), (1, 2, 3, 4, 8, 12), (1, 2, 4, 8, 16)))
    for columns in families:
        r = max(columns).bit_length()
        steps = [rng.sample(range(2*r), 2) for _ in range(8*r)]
        def scramble(x):
            for i, j in steps:
                x ^= ((x >> i) & 1) << j
            return x
        hidden = {}
        for h in columns:
            p = [scramble(h), scramble(h << r), scramble(h ^ (h << r))]
            rng.shuffle(p)
            hidden[tuple(sorted(p))] = h
        lines = list(hidden)
        rng.shuffle(lines)
        result = binary_sheet_coordinates(lines)
        cols = [hidden[p] for p in result.planes]
        expected = closure_components(cols)
        assert result.rotation_nullity == expected
        eq = rotation_equations(result.planes)
        allowed = []
        for mask in range(1 << len(cols)):
            if all((mask & v).bit_count() % 2 == b for v, b in eq):
                allowed.append(mask)
                found, rays = coordinates_with_rotations(result.planes, mask)
                assert found == result.columns
                assert all(set((a,b,a^b)) == set(p) for p,(a,b) in zip(result.planes,rays,strict=True))
        assert len(allowed) == 1 << expected
        selections += len(allowed)
        for mask in range(1 << len(cols)):
            ix = [i for i in range(len(cols)) if mask >> i & 1]
            assert rank([cols[i] for i in ix]) == rank([result.columns[i] for i in ix])
            measurements += 1
        cases += 1
    failures = [
        ([(1,2,3), (1,4,5)], "meet on a nonzero"),
        ([(9,35,42), (6,41,47), (27,40,51), (10,19,25)], "no linear order-three"),
        ([(1,2,3), (4,8,12), (5,10,15), (7,9,14)], "scaled into the binary subfield"),
    ]
    for lines, diagnosis in failures:
        try:
            binary_sheet_coordinates(lines)
        except ValueError as exc:
            assert diagnosis in str(exc)
        else:
            raise AssertionError("an incompatible family was accepted")
    uniform = distinct_planes(failures[-1][0])
    eq = rotation_equations(uniform)
    orientations = [m for m in range(16) if all((m & v).bit_count()%2 == b for v,b in eq)]
    assert len(orientations) == 2
    for m in orientations:
        try:
            coordinates_with_rotations(uniform, m)
        except ValueError as exc:
            assert "scaled into the binary subfield" in str(exc)
        else:
            raise AssertionError("one orientation realized the four-point line over the binary field")
    print("Scrambled binary systems, all feasible rotations, subset ranks, rejected cases",
          cases, selections, measurements, len(failures), flush=True)


if __name__ == "__main__":
    check()
