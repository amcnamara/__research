"""Audit the positive projection from ordinary signed-clause coordinates and decoded endpoints."""

from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, product
from math import comb

from first_negations_on_pure_ternary_affine_sat import binary_rank_leaf, recursive_print
from three_named_cells_in_a_proper_sat_permission_grid import permission_index


def source_projection(host):
    """Publisher's sparse original permission map. All unlisted coordinates have value one."""
    wires = {}
    for row in host.checks:
        for clause in row.clauses():
            index = permission_index(host.names, clause)
            assert index not in wires
            wires[index] = row.permission
    return wires


def colex_name(n, value, degree):
    lo, hi = degree - 1, n
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if comb(mid, degree) <= value:
            lo = mid
        else:
            hi = mid
    return lo


@lru_cache(maxsize=40000)
def decode_corner(n, coordinate):
    """Reverse the colex rank of the three reflected names, then evaluate the public signs."""
    scope, sign = divmod(coordinate, 8)
    remaining = comb(n, 3) - 1 - scope
    names = []
    for degree in (3, 2, 1):
        value = colex_name(n, remaining, degree)
        names.append(n - value)
        remaining -= comb(value, degree)
    assert remaining == 0 and 1 <= names[0] < names[1] < names[2] <= n
    return tuple(v if sign & (4 >> k) else -v for k, v in enumerate(names))


def read_packets(n, positions):
    """The signed CNF is the only input to the equation reader."""
    scopes = defaultdict(set)
    rows = []
    for pos in positions:
        row = decode_corner(n, pos)
        rows.append(row)
        scopes[tuple(map(abs, row))].add(tuple(a < 0 for a in row))
    equations = []
    for names, invalid in scopes.items():
        parities = {sum(s) % 2 for s in invalid}
        assert len(invalid) == 4 and len(parities) == 1
        rhs = 1 - parities.pop()
        equations.append((sum(1 << (v - 1) for v in names), rhs))
    return rows, equations


def certificate(equations):
    """Low pivots with row provenance. A negative answer certifies zero equals one."""
    basis = {}
    for j, (vector, rhs) in enumerate(equations):
        trace = 1 << j
        while vector:
            bit = vector & -vector
            if bit not in basis:
                basis[bit] = vector, rhs, trace
                break
            other, value, used = basis[bit]
            vector ^= other
            rhs ^= value
            trace ^= used
        else:
            if rhs:
                parity = union = 0
                for k, (a, b) in enumerate(equations):
                    if trace >> k & 1:
                        union ^= a
                        parity ^= b
                assert union == 0 and parity == 1
                return None, trace.bit_count()
    word = 0
    for bit in sorted(basis, reverse=True):
        vector, rhs, _ = basis[bit]
        if ((word & vector).bit_count() & 1) != rhs:
            word |= bit
    assert all(((word & vector).bit_count() & 1) == rhs for vector, rhs in equations)
    return word, 0


def expected_form(word):
    # a+bz at 0, 1 and alpha in F2[alpha]/(alpha²+alpha+1).
    a, b = word & 3, word >> 2
    alpha_b = ((b & 1) << 1) ^ (3 if b & 2 else 0)
    return a | ((a ^ b) << 2) | ((a ^ alpha_b) << 4)


def leaf(mask):
    selected = 63 & ~mask
    targets = 15 & ~(mask >> 6)
    return any(expected_form(w) & selected == 0 and w & targets == targets for w in range(16))


def flat_selectors(masks):
    return sum(m << (10 * j) for j, m in enumerate(masks))


def fixture(depth):
    return recursive_print(depth, binary_rank_leaf, 2, 2, 3)


def name_and_wire_counts():
    out = []
    source_instances = 0
    for depth in range(5):
        g = fixture(depth)
        p = g.split_occurrences()
        leaf_count = (1 << (depth + 1)) - 1
        join_count = (1 << depth) - 1
        e, v = len(g.checks), len({a for row in g.checks for a in row.names})
        assert v == g.names == 4 + 16 * leaf_count
        assert e == 5 + 21 * leaf_count + join_count
        links = 3 * e - v
        assert p.names == 3 * e + 8 * links
        assert len(p.checks) == e + 6 * links and p.inputs == 10 * leaf_count
        scopes = [tuple(sorted(row.names)) for row in p.checks]
        repeats = Counter(pair for scope in scopes for pair in combinations(scope, 2))
        degrees = Counter(x for scope in scopes for x in scope)
        assert max(repeats.values()) == 1 and max(degrees.values()) == 3
        assert len(degrees) == p.names
        projection = source_projection(p)
        counts = Counter(projection.values())
        assert [counts[i] for i in range(p.inputs)] == [4] * p.inputs
        assert counts[None] == 4 * (len(p.checks) - p.inputs)
        width = 8 * comb(p.names, 3)
        assert len(projection) <= width and min(projection) >= 0 and max(projection) < width
        out.append((depth, p.names, len(p.checks), width, counts[None], 4 * p.inputs))
        source_instances += len(projection)
    return out, source_instances


def received(host, mask, projection, *, pinned=True):
    # Re-read the emitter's actual list. Compare every zero with what the independently
    # applied one-rail restriction requests in a length-L all-one default array.
    positions = {permission_index(host.names, c) for c in host.required_rows(mask, pinned=pinned)}
    expected = {j for j, switch in projection.items() if switch is None or not mask >> switch & 1}
    if not pinned:
        expected -= {permission_index(host.names, c) for c in host.checks[host.root_pin].clauses()}
    assert positions == expected
    rows, equations = read_packets(host.names, sorted(positions))
    word, length = certificate(equations)
    if word is not None:
        assert all(any(bool(word & (1 << (abs(a) - 1))) == (a > 0) for a in row) for row in rows)
    return rows, equations, word, length


def literal_restrictions():
    host = fixture(2).split_occurrences()
    projection = source_projection(host)
    no, yes = 496, 504
    assert yes ^ no == 8 and not leaf(no) and leaf(yes)
    upper, lower = 1023, 0
    assert leaf(upper) and not leaf(lower)
    tests = row_scores = forced = free = 0
    negative_lengths = []
    # At an H=1 error use a first AND whose guard is zero in this particular Z.
    # At an H=0 error use a first OR whose guard is one. In both cases take an
    # actual occurrence of the appropriate source bit on the final ordinary file.
    representative = {s: i for i, s in projection.items() if s is not None}

    def mount(down, moving):
        return [moving, lower, yes] if down else [upper, moving, no]

    def mount_outer(down, inner):
        return inner + [lower] * 3 + [yes] if down else [upper] * 3 + inner + [no]

    def actual_switch(pos, mask):
        s = projection[pos]
        assert s is not None
        return bool(mask >> s & 1)

    seen = set()
    for probe, expected in ((no, False), (yes, True)):
        mask = flat_selectors([upper] * 3 + [lower] * 3 + [probe])
        _, _, word, _ = received(host, mask, projection)
        assert (word is not None) == expected
        if expected:
            g = actual_switch(representative[0], mask) and actual_switch(representative[60], mask)
        else:
            g = actual_switch(representative[30], mask) or actual_switch(representative[64], mask)
        assert g != expected
    for down1, down2 in product((False, True), repeat=2):
        for moving in (no, yes, lower, upper, 0b1010101010, 0b0101010101):
            inner = mount(down2, moving)
            parts = mount_outer(down1, inner)
            mask = flat_selectors(parts)
            rows, eqs, word, refute = received(host, mask, projection)
            assert (word is not None) == leaf(moving)
            row_scores += len(rows)
            if word is not None:
                assert word >> (host.root - 1) & 1
                free += 1
            else:
                negative_lengths.append(refute)
                forced += 1
            for down, start, right, fresh in ((down1, 0, 3, 6), (down2, 0 if down1 else 3,
                                                            1 if down1 else 4, 2 if down1 else 5)):
                data = actual_switch(representative[10 * (start if down else right)], mask)
                guard = actual_switch(representative[10 * fresh + (0 if down else 4)], mask)
                inverted = not ((data and guard) if down else (data or guard))
                assert inverted == down
                seen.add((down, data))
            # Undo just the four true root clauses. The all-zero word becomes feasible.
            rows0, eqs0, word0, _ = received(host, mask, projection, pinned=False)
            assert len(rows0) == len(rows) - 4 and all(b == 0 for _, b in eqs0)
            assert word0 == 0
            root_word, _ = certificate([*eqs0, (1 << (host.root - 1), 1)])
            assert (root_word is not None) == leaf(moving)
            tests += 1
    assert len(seen) == 4 and forced and free
    return tests, forced, free, row_scores, min(negative_lengths), max(negative_lengths)


def small_dense():
    host = recursive_print(0, binary_rank_leaf, 1, 1, 2).split_occurrences()
    projection = source_projection(host)
    assert host.names == 206
    total = yes = no = 0
    for m in range(8):
        raw = host.permission_vector(m)
        assert len(raw) == 8 * comb(206, 3)
        indices = set()
        at = raw.find(0)
        while at != -1:
            indices.add(at)
            at = raw.find(0, at + 1)
        assert indices == {j for j, s in projection.items() if s is None or not m >> s & 1}
        rows, eqs = read_packets(host.names, sorted(indices))
        word, proof = certificate(eqs)
        expected = bool(m & 4) or (m & 3) == 3
        assert (word is not None) == expected
        yes += expected
        no += not expected
        total += len(raw)
    return total, yes, no


def literal_f4_boundary():
    import hashlib
    import z3

    host = fixture(0).split_occurrences()
    counts = []
    digests = []
    zeros = []
    for mask in (496, 504):
        raw = host.permission_vector(mask)
        digests.append(hashlib.sha256(raw).hexdigest())
        positions = set()
        j = raw.find(0)
        while j >= 0:
            positions.add(j)
            j = raw.find(0, j+1)
        assert len(raw) == 211119840
        del raw
        zeros.append(positions)
        _, eqs = read_packets(host.names, sorted(positions))
        word, length = certificate(eqs)
        assert (word is not None) == (mask == 504)
        counts.append(len(positions))
    released = sorted(zeros[0] - zeros[1])
    assert len(released) == 4 and zeros[1] <= zeros[0]
    bits = [None, *[z3.Bool(f"rawF4_{k}") for k in range(host.names)]]
    solver = z3.Solver()

    def clause(pos):
        return z3.Or(*[bits[v] if v > 0 else z3.Not(bits[-v])
                       for v in decode_corner(host.names, pos)])

    solver.add(*[clause(pos) for pos in zeros[1]])
    individual = []
    for pos in released:
        if solver.check(*[clause(other) for other in released if other != pos]) == z3.sat:
            individual.append(pos)
    assert len(individual) == 1
    return counts, released, individual[0], digests


def all_selector_values():
    host = fixture(0).split_occurrences()
    projection = source_projection(host)
    base_pos = [j for j, s in projection.items() if s is None]
    _, fixed = read_packets(host.names, base_pos)
    variables = []
    for s in range(10):
        _, group = read_packets(host.names, [j for j, selector in projection.items() if selector == s])
        assert len(group) == 1
        variables.append(group[0])
    # Independent direct-field oracle is compared to all actual observations at all ten bits.
    decisions = []
    for mask in range(1024):
        word, proof = certificate(fixed + [a for s, a in enumerate(variables) if not mask >> s & 1])
        assert (word is not None) == leaf(mask)
        decisions.append(word is not None)
    for absence in range(64):
        probes = [decisions[absence | ((15 ^ (1 << j)) << 6)] for j in range(4)]
        kernel = [w for w in range(16) if expected_form(w) & (~absence & 63) == 0]
        assert any(probes) == (len(kernel) > 1)
        if absence == 9:
            assert probes == [True, False, True, True] and not decisions[absence]
    # Grouping the two bit columns of each field symbol loses a rank decision.
    def cover(m):
        return tuple(bool((~m >> j) & 3) for j in (0, 2, 4))

    differing = [(a, b) for a, b in combinations(range(64), 2) if cover(a) == cover(b)
                 and any(decisions[a | ((15 ^ (1 << j)) << 6)] for j in range(4))
                 != any(decisions[b | ((15 ^ (1 << j)) << 6)] for j in range(4))]
    assert differing[0] == (0, 9) and decisions[35] and decisions[1023 ^ 35]
    return sum(decisions), differing[0], len(differing)


if __name__ == "__main__":
    for names in range(3, 20):
        indexed = 0
        for scope in combinations(range(1, names + 1), 3):
            for signs in product((-1, 1), repeat=3):
                assert decode_corner(names, indexed) == tuple(a * b for a, b in zip(scope, signs))
                indexed += 1
    counts, coordinates = name_and_wire_counts()
    print("depth, names, packets, full permissions, constant zeros, copied selectors", counts, coordinates, flush=True)
    print("dense original positions, SAT, UNSAT", *small_dense(), flush=True)
    print("dense F4 row counts, released quartet, effective single corner and digests", *literal_f4_boundary(), flush=True)
    print("actual F4 surviving masks and binary rank changes within fixed symbol supports", *all_selector_values(), flush=True)
    print("two nested restrictions, forced/free, signed rows, parity certificate range", *literal_restrictions(), flush=True)
