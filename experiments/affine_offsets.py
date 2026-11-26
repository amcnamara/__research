"""Check the offset hyperplanes against direct assignment and offset enumeration."""

from itertools import product
from random import Random

from additive_blocks import basis, span


def parity(value):
    return value.bit_count() % 2


def evaluation(rows, assignment):
    return sum(parity(row & assignment) << j for j, row in enumerate(rows))


def offsets_of_sites(sites):
    starts = []
    end = 0
    for site in sites:
        starts.append(end)
        end += len(site)
    return starts


def core(sites):
    deficiencies = []
    for mask in range(1 << len(sites)):
        chosen = [row for i, site in enumerate(sites) if mask >> i & 1 for row in site]
        deficiencies.append(mask.bit_count() - len(basis(chosen)))
    deficit = max(deficiencies)
    minimum = min((m for m, val in enumerate(deficiencies) if val == deficit), key=int.bit_count)
    return deficit, [i for i in range(len(sites)) if minimum >> i & 1]


def allowed_offsets(sites, variables):
    starts = offsets_of_sites(sites)
    width = sum(map(len, sites))
    rows = sum(sites, [])
    nonzero = [value for value in range(1 << width)
               if all((value >> start) % (1 << len(site)) for start, site in zip(starts, sites))]
    return {evaluation(rows, x) ^ value for x in range(1 << variables) for value in nonzero}


def hyperplanes(sites, variables):
    rows = sum(sites, [])
    width = len(rows)
    starts = offsets_of_sites(sites)
    code = {evaluation(rows, x) for x in range(1 << variables)}
    planes = []
    for direction in range(1 << width):
        if direction in code or any(parity(direction & p) for p, _, _ in planes):
            continue
        for coords in product(*(range(start, start + len(site)) for start, site in zip(starts, sites))):
            lifted = [rows[j] | ((direction >> j & 1) << variables) for j in coords]
            if len(basis(lifted)) == len(sites):
                break
        else:
            raise AssertionError("missing full transversal")
        relation = next(p for p in range(1, 1 << len(coords))
                        if not any(parity(p & evaluation([rows[j] for j in coords], 1 << k))
                                   for k in range(variables)))
        normal = sum(1 << j for i, j in enumerate(coords) if relation >> i & 1)
        assert parity(normal & direction) == 1
        planes.append((normal, parity(normal), coords))
    assert len(planes) == width - (len(sites) - 1)
    candidate = {b for b in range(1 << width) if all(parity(b & p) != rhs for p, rhs, _ in planes)}
    assert {b ^ min(candidate) for b in candidate} == code
    for p, rhs, coords in planes:
        selected_width = len(coords)
        image = {evaluation([rows[j] for j in coords], x) for x in range(1 << variables)}
        for b in range(1 << width):
            target = ((1 << selected_width) - 1) ^ sum(((b >> j) & 1) << i for i, j in enumerate(coords))
            assert (target in image) == (parity(b & p) == rhs)
    return candidate


def random_checks():
    rng = Random(1101)
    stats = [0, 0, 0, 0]
    for _ in range(450):
        variables = rng.randrange(1, 6)
        m = rng.randrange(1, 6)
        widths = [1] * m
        for _ in range(rng.randrange(0, 11 - m)):
            widths[rng.randrange(m)] += 1
        sites = [[rng.randrange(1 << variables) for _ in range(k)] for k in widths]
        deficit, indices = core(sites)
        if deficit > 1:
            continue
        total_width = sum(widths)
        actual = allowed_offsets(sites, variables)
        if deficit == 0:
            assert len(actual) == 1 << total_width
            stats[0] += 1
            continue
        pieces = [sites[i] for i in indices]
        selected_width = sum(map(len, pieces))
        candidate = hyperplanes(pieces, variables)
        missing_core = set(range(1 << selected_width)) - allowed_offsets(pieces, variables)
        assert not missing_core or missing_core == candidate
        starts = offsets_of_sites(sites)
        projected = [j for i in indices for j in range(starts[i], starts[i] + widths[i])]
        for b in range(1 << total_width):
            restriction = sum(((b >> j) & 1) << k for k, j in enumerate(projected))
            assert (b not in actual) == (restriction in missing_core)
        stats[1 + bool(missing_core)] += 1
        stats[3] += len(indices) < m
    return stats


def fano_check():
    sites = [[g, g << 3] for g in range(1, 8)]
    actual = allowed_offsets(sites, 6)
    code = {evaluation(sum(sites, []), x) for x in range(64)}
    assert set(range(4 ** 7)) - actual == code
    return len(actual), len(code)


if __name__ == "__main__":
    print("zero deficit, full at one, one bad coset, proper one-cores:", random_checks())
    print("Fano feasible and infeasible affine words:", fano_check())
