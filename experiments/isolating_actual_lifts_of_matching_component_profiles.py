"""Simultaneous isolation and exact-matching readout for every local parity value."""

from affine_component_profiles_for_three_shore_sat_matchings import color_profile, profile_table
from projective_character_isolation import integer_det
from quantum_source_fingerprint import fwht


def isolated_lifts(triples, edges, first, second, basis, weights):
    """Return only checked matchings, even if the weights have ties or cancellations."""
    indices = sorted(edges)
    left = {v: j for j, v in enumerate(sorted({triples[e][first] for e in edges}))}
    right = {v: j for j, v in enumerate(sorted({triples[e][second] for e in edges}))}
    n = len(left)
    group = {e: 1 << j for j, es in enumerate(basis) for e in es}
    flags = [group.get(e, 0) for e in indices]
    endpoints = [(left[triples[e][first]], right[triples[e][second]]) for e in indices]
    width = 2*n+1
    magnitudes = [1 << (width*weights[e]) for e in indices]
    samples = [[] for _ in range(len(indices)+1)]
    rank = len(basis)
    for character in range(1 << rank):
        matrix = [[0]*n for _ in range(n)]
        signed = [-w if character & flag else w for flag, w in zip(flags, magnitudes, strict=True)]
        for (a, b), weight in zip(endpoints, signed, strict=True):
            matrix[a][b] += weight
        samples[0].append(integer_det(matrix))
        cofactors = {}
        for pos, ((a, b), weight) in enumerate(zip(endpoints, signed, strict=True), 1):
            if (a, b) not in cofactors:
                minor = [row[:b]+row[b+1:] for i,row in enumerate(matrix) if i != a]
                cofactors[a, b] = (-1)**(a+b)*integer_det(minor)
            samples[pos].append(weight*cofactors[a, b])

    def first_degree(value):
        if not value:
            return None
        # The unnormalized transform contains an additional common factor 2^rank.
        return ((value & -value).bit_length()-1-rank)//width

    degrees = [[first_degree(value) for value in fwht(row)] for row in samples]
    table = {}
    for profile, degree in enumerate(degrees[0]):
        if degree is None:
            continue
        picked = {e for j,e in enumerate(indices, 1) if degrees[j][profile] == degree}
        if (len(picked) != n or len({triples[e][first] for e in picked}) != n
                or len({triples[e][second] for e in picked}) != n):
            continue
        label = 0
        for e in picked:
            label ^= group.get(e, 0)
        if label == profile:
            table[color_profile(triples, picked, 3-first-second)] = picked
    return table


def acquire_by_isolation(triples, edges, first, second, basis, *, rng):
    """Always return the complete table. Affine inputs take expected O*(2^r) work."""
    result = {}
    rank = len(basis)
    for iteration in range(1, 3*rank+3):
        weights = {e: rng.randint(1, 2*len(edges)) for e in sorted(edges)}
        result.update(isolated_lifts(triples, edges, first, second, basis, weights))
        if len(result) == 1 << rank:
            return result, iteration
    table, trials = profile_table(triples, edges, first, second, basis)
    return table, iteration+trials
