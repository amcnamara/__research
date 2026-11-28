"""Exact occupation-projector Gram on a fully compiled classical NAE NO source."""

from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, product

from always_colorable_four_sign_readout import margulis
from contextual_plane_relaxation import (
    BITS3, I4, ZERO, add, check_classical_block, local_minima, mul, observable,
    scale, split_clauses, square_contexts, trace,
)


OBS_SCALE = 8
PROJ_SCALE = (2 * OBS_SCALE)**3
IDENTITY = scale(OBS_SCALE, I4)


def signed(site, negated):
    return -site if negated else site


def native_fixture(contexts):
    values = [None]
    witness = [0]
    rows = []
    refs = []

    def site(matrix, bit=0):
        values.append(matrix)
        witness.append(bit)
        return len(values) - 1

    old_sites = [site(IDENTITY) for _ in range(3)]
    # The eight forbidden old assignments leave minimum old 3SAT loss exactly one.
    assert all(sum(word == forbidden for forbidden in BITS3) == 1 for word in BITS3)
    for old_forbidden in BITS3:
        old = [signed(v, b) for v, b in zip(old_sites, old_forbidden)]
        square = [None] * 9
        for indices, _, matrices, _ in contexts[:3]:
            for i, matrix in zip(indices, matrices):
                square[i] = site(scale(OBS_SCALE, matrix))
        assert all(square)
        for indices, parity, _, projectors in contexts:
            for forbidden in BITS3:
                if sum(forbidden) % 2 == parity:
                    continue
                guards = [signed(square[i], b) for i, b in zip(indices, forbidden)]
                words = [tuple(old_forbidden) + tuple(x ^ b for x, b in zip(w, forbidden)) for w in BITS3]
                helpers = [tuple(int(not any(w[:stop])) for stop in (2, 3, 4)) for w in words]
                chain = [site(observable(projectors, [h[j] for h in helpers]), helpers[0][j])
                         for j in range(3)]
                a, b, c = old
                d, e, f = guards
                u, v, w = chain
                triples = [(a, b, u), (-u, c, v), (-v, d, w), (-w, e, f)]
                tables = [split_clauses(word, h) for word, h in zip(words, helpers)]
                for j, (a, b, c) in enumerate(triples):
                    s_bits = [int(not any(t[j][:2])) for t in tables]
                    s = site(observable(projectors, s_bits), s_bits[0])
                    ref = site(IDENTITY)
                    refs.append(ref)
                    rows.extend(((a, b, s), (-s, c, ref)))

    initial_rows = len(rows)
    assert len(refs) == 96 * 8 and initial_rows == 2 * len(refs)
    nrefs, links = margulis(len(refs))
    refs.extend(site(IDENTITY) for _ in range(nrefs - len(refs)))
    for i, j in links:
        for _ in range(3):  # 3 times the expansion 2/5 exceeds one.
            h = site(IDENTITY)
            rows.extend(((refs[i], -refs[j], h), (refs[i], -refs[j], -h)))
    assert all(len(set(map(abs, row))) == 3 for row in rows)
    bits = lambda row: [witness[abs(v)] ^ (v < 0) for v in row]
    assert sum(len(set(bits(row))) == 1 for row in rows) == 1

    # Conversely a perfect word would satisfy every synchronization pair. The
    # generator checks connectivity, hence after global reversal all refs are
    # zero. The exhaustive classical-block control proves a failed old clause
    # then costs at least one even with all square and compiler helpers optimized.
    histogram = check_classical_block(contexts, local_minima())
    assert min(histogram) == 1
    return values, rows, initial_rows


@cache
def multiply(a, b):
    return mul(a, b)


@cache
def add_scaled_spectral(a, bit):
    return add(IDENTITY, scale(1 - 2 * bit, a))


@cache
def joint_projector(operators, raw_bits):
    a, b, c = [add_scaled_spectral(o, bit) for o, bit in zip(operators, raw_bits)]
    return multiply(multiply(a, b), c)


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def reflected(matrix):
    return tuple(matrix[4 * (i % 4) + j % 4] * (1 if i < 4 else -1)
                 if i // 4 == j // 4 else 0 for i, j in product(range(8), repeat=2))


def check_projectors(observables, rows):
    for a in set(observables[1:]):
        assert all(a[4*i+j] == a[4*j+i] for i, j in product(range(4), repeat=2))
        assert multiply(a, a) == scale(OBS_SCALE**2, I4)
    matrices = []
    index = {}

    def projector_id(p):
        if p not in index:
            index[p] = len(matrices)
            matrices.append(p)
        return index[p]

    # At site i and each Boolean value, record every projector type that occurs.
    at_site = defaultdict(lambda: (set(), set()))
    subsets = {width: defaultdict(lambda w=width: [0] * (1 << w)) for width in (1, 2, 3)}
    occupied = Counter()
    supported = 0
    for row in rows:
        variables = tuple(abs(v) for v in row)
        operators = tuple(observables[v] for v in variables)
        for a, b in combinations(operators, 2):
            assert multiply(a, b) == multiply(b, a)
        block = []
        raw_assignments = []
        for bits in BITS3:
            p = joint_projector(operators, bits)
            if len({b ^ (v < 0) for b, v in zip(bits, row)}) == 1:
                assert p == ZERO
                continue
            pid = projector_id(p)
            block.append(p)
            raw_assignments.append(bits)
            occupied[pid] += 1
            supported += p != ZERO
            for v, bit in zip(variables, bits):
                at_site[v][bit].add(pid)
        assert len(block) == 6
        assert tuple(map(sum, zip(*block))) == scale(PROJ_SCALE, I4)
        assert all(multiply(a, b) == ZERO for a, b in combinations(block, 2))
        # Count visits to shared-site subsets in canonical variable order. The
        # union of disagreements counts every FGLSS edge, also inside one clause.
        order = sorted(range(3), key=variables.__getitem__)
        for width, table in subsets.items():
            for positions in combinations(order, width):
                counts = table[tuple(variables[j] for j in positions)]
                for bits in raw_assignments:
                    counts[sum(bits[j] << t for t, j in enumerate(positions))] += 1
    conflict_types = set()
    for v, (zero, one) in at_site.items():
        a = observables[v]
        for bit, types in enumerate((zero, one)):
            for typ in types:
                p = matrices[typ]
                expect = scale((1 - 2 * bit) * OBS_SCALE, p)
                assert multiply(a, p) == multiply(p, a) == expect
        conflict_types.update(tuple(sorted((u, w))) for u in zero for w in one)
    edge_count = 0
    for width, table in subsets.items():
        mask = (1 << width) - 1
        hits = sum(counts[x] * counts[x ^ mask] for counts in table.values() for x in range((mask + 1) // 2))
        edge_count += (-1)**(width - 1) * hits
    assert edge_count >= 15 * len(rows)
    assert all(multiply(matrices[u], matrices[v]) == ZERO for u, v in conflict_types)

    ref = scale(PROJ_SCALE, I4)
    spins = [add(ref, scale(-2, p)) for p in matrices]  # B_v = I - 2 P_v
    vectors = [reflected(b) for b in spins + [ref]]
    gram_den = 8 * PROJ_SCALE**2  # normalized trace, including the doubled blocks
    anchor = vectors[-1]
    for p, b, vector in zip(matrices, spins, vectors):
        assert multiply(p, p) == scale(PROJ_SCALE, p)
        assert multiply(b, b) == scale(PROJ_SCALE**2, I4)
        assert sum(vector[9 * j] for j in range(8)) == 0
        assert dot(vector, vector) == gram_den
    assert sum(anchor[9*j] for j in range(8)) == 0 and dot(anchor, anchor) == gram_den
    marg = [dot(anchor, v) for v in vectors[:-1]]
    for u, v in conflict_types:
        assert gram_den - marg[u] - marg[v] + dot(vectors[u], vectors[v]) == 0
    numerator = sum(count * (gram_den - marg[pid]) for pid, count in occupied.items())
    assert numerator == 2 * gram_den * len(rows)
    assert any(multiply(a, b) != multiply(b, a) for a, b in combinations(matrices, 2))
    assert occupied[index[ZERO]] > 0
    return sum(occupied.values()), supported, len(matrices), edge_count, len(conflict_types)


if __name__ == "__main__":
    obs, triples, guarded = native_fixture(square_contexts())
    vertices, supported, types, edges, pairs = check_projectors(obs, triples)
    print(f"classical NO with minimum one: {guarded} guarded rows, {len(triples)-guarded} synchronization rows")
    print(f"{vertices} FGLSS vertices, {supported} supported, {types} distinct projector types")
    print(f"{edges} distinct conflict edges, {pairs} orthogonal type pairs witnessed by raw site disagreements")
    print(f"fair reflected Gram via exact vectors; occupation score {len(triples)} on {len(triples)} clauses")
