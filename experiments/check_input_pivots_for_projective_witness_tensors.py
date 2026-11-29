"""Compare named pivot minors and the full signed score with independent truth and transfer controls."""

from collections import Counter
from itertools import combinations, product
from math import isqrt, prod
from random import Random

from counting_witnesses_from_prime_field_scores import padding_score
from input_pivots_for_projective_witness_tensors import WitnessProducts, padded_cross_score
from pinned_gate_sign_cnf import zero_pad_rows
from typical_projective_scores_of_three_cnf import bounded_occurrence_core, ternary_padded_formula


def rank(matrix, prime):
    """Eliminate by columns using the first remaining row with a nonzero coefficient."""
    matrix = [[v % prime for v in row] for row in matrix]
    height = 0
    for j in range(len(matrix[0]) if matrix else 0):
        above = next((i for i in range(height, len(matrix)) if matrix[i][j]), None)
        if above is None:
            continue
        matrix[height], matrix[above] = matrix[above], matrix[height]
        for i in range(height + 1, len(matrix)):
            a, b = matrix[height][j], matrix[i][j]
            matrix[i] = [(a*x - b*y) % prime for x, y in zip(matrix[i], matrix[height])]
        height += 1
    return height


def literal_test(rows, bits):
    return all(any(bits[abs(v)] == int(v > 0) for v in row) for row in rows)


def words(n):
    return range(1 << n)


def forbid(names, mask):
    return tuple(-v if mask >> j & 1 else v for j, v in enumerate(names))


def check_small(rows, order, rng):
    n = len(order)
    table = [int(literal_test(rows, dict(zip(order, ((x >> i) & 1 for i in range(n))))))
             for x in words(n)]
    model = WitnessProducts(rows, order, n)
    assert table == [int(model.accepts(x)) for x in words(n)]
    ranks = []
    checked_cuts = 0
    for prime in (2, 3, 5):
        minors = model.pivots(prime, n)
        assert (minors is None) == (not any(table))
        dimensions = []
        for cut in range(1, n):
            full = [[table[a | (b << cut)] for b in words(n-cut)] for a in words(cut)]
            dimension = rank(full, prime)
            dimensions.append(dimension)
            if minors is not None:
                left, right, matrix = minors[cut-1]
                assert all(a < 1 << cut for a in left)
                assert all(b & ((1 << cut) - 1) == 0 for b in right)
                assert matrix == [[table[a | b] for b in right] for a in left]
                assert len(left) == len(right) == rank(matrix, prime) == dimension
            else:
                assert dimension == 0
            checked_cuts += 1
        ranks.append(dimensions)
        for _ in range(3):
            activities = [(rng.randrange(prime), rng.randrange(prime)) for _ in order]
            expected = sum(t*prod(pair[(x >> i) & 1] for i, pair in enumerate(activities))
                           for x, t in enumerate(table)) % prime
            assert model.cross_score(activities, prime, minors) == model.direct_score(activities, prime) == expected
    return checked_cuts, int(ranks[0] != ranks[1])


def grid_family(k, repeats, side):
    """Raw degree-seven-or-eight signed grid and independent coordinate roles for checking."""
    pairs = list(combinations(range(k), 2))
    next_name = 1

    def fresh(count):
        nonlocal next_name
        names = list(range(next_name, next_name+count))
        next_name += count
        return names

    data = {pair: fresh(repeats) for pair in pairs}
    clones = [fresh(2*side**2) for _ in range(k)]
    pads = []
    rows = []
    for group in clones:
        edges = []
        for y, x in product(range(side), repeat=2):
            i = 2*(y*side+x)
            edges.append((group[i], group[i+1]))
            if x+1 < side:
                edges.append((group[i], group[i+2]))
            if y+1 < side:
                edges.append((group[i+1], group[i+2*side+1]))
        for v, w in edges:
            h, j, l = fresh(3)
            pads.extend((h, j, l))
            rows.extend(zero_pad_rows((h, j, l)))
            rows.extend(((-v, w, h), (v, -w, j)))
    remaining = [iter(group) for group in clones]
    for (a, b), names in data.items():
        for name in names:
            rows.append((-next(remaining[a]), -next(remaining[b]), name))
    return rows, data, clones, pads, list(range(1, next_name))


def scramble(rows, order, weights, rng):
    """Relabel all sites sparsely, flip both literals and activity entries, shuffle the rows."""
    new = [9+13*i for i in range(len(order))]
    rng.shuffle(new)
    labels = dict(zip(order, new))
    signs = {v: rng.choice((-1, 1)) for v in order}
    signed = []
    for row in rows:
        literals = [labels[abs(v)] * signs[abs(v)] * (1 if v > 0 else -1) for v in row]
        rng.shuffle(literals)
        signed.append(tuple(literals))
    rng.shuffle(signed)
    activities = {labels[v]: weights[v][::signs[v]] for v in order}
    return signed, labels, activities, signs


def grid_test(k, repeats, side, rng, all_cuts):
    rows, data, clones, pads, order = grid_family(k, repeats, side)
    prime = 101
    weights = {v: (rng.randrange(1, prime), rng.randrange(1, prime)) for v in order}
    assert max(Counter(abs(v) for row in rows for v in row).values()) <= 8
    assert all(len(row) == len(set(map(abs, row))) == 3 for row in rows)
    received, labels, activities, signs = scramble(rows, order, weights, rng)
    model = WitnessProducts(received, [labels[v] for v in order], k)
    assert len(model.cover) == k and len(model.terms) == 2**k
    expected = 0
    cut = sum(map(len, data.values()))
    distinguished = [s for s in words(k) if s == 0 or s.bit_count() >= 2]
    prefixes, suffixes = {}, {}
    for s in words(k):
        bits = {v: 0 for v in pads}
        for i, group in enumerate(clones):
            bits.update((v, s >> i & 1) for v in group)
        value = prod(weights[v][bit] for v, bit in bits.items()) % prime
        suffix = sum((bit ^ int(signs[v] < 0)) << (v-1) for v, bit in bits.items())
        for (a, b), names in data.items():
            required = (s >> a & s >> b & 1) == 1
            value = value * prod(weights[v][1] if required else sum(weights[v]) for v in names) % prime
            bits.update((v, int(required)) for v in names)
        assert literal_test(rows, bits)
        word = sum((bit ^ int(signs[v] < 0)) << (v-1) for v, bit in bits.items())
        assert model.accepts(word)
        if s in distinguished:
            suffixes[s] = suffix
            prefixes[s] = word & ((1 << cut)-1)
        expected = (expected + value) % prime
    weighted = [activities[labels[v]] for v in order]
    assert model.direct_score(weighted, prime) == expected
    explicit = [[int(model.accepts(prefixes[s] | suffixes[t])) for t in distinguished] for s in distinguished]
    assert rank(explicit, prime) == len(distinguished) == (1 << k)-k
    if all_cuts:
        minors = model.pivots(prime, 0)
        assert len(minors[cut-1][0]) == len(distinguished)
        assert model.cross_score(weighted, prime, minors) == expected
    return len(order), len(rows), len(distinguished)


def interleaved_test():
    pairs = 4
    rows = []
    for i in range(1, pairs+1):
        v, w, h = i, i+pairs, i+2*pairs
        rows.extend(forbid((v, w, h), mask) for mask in range(8) if (mask ^ (mask >> 1)) & 1)
    model = WitnessProducts(rows, range(1, 3*pairs+1), 0)
    try:
        model.pivots(3, pairs-1)
    except ValueError as e:
        assert "cross" in str(e)
    else:
        raise AssertionError("an interleaved free equality class disappeared")
    assert len(model.pivots(3, pairs)[pairs-1][0]) == 2**pairs
    grouped = [v for i in range(1, pairs+1) for v in (i, i+pairs, i+2*pairs)]
    other = WitnessProducts(rows, grouped, 0)
    assert max(len(p[0]) for p in other.pivots(3, 1)) == 2
    assert model.direct_score([(1, 1)]*(3*pairs), 3) == (1 << (2*pairs)) % 3


def compiler_test():
    rows, data, _, _, order = grid_family(3, 2, 2)
    printed, names, _ = bounded_occurrence_core(rows, len(order))
    model = WitnessProducts(printed, range(1, names+1), 3)
    assert len(model.cover) == 3 and len(model.terms) == 8
    # Free classes consist only of the original private data, each used in one work row.
    assert all(root in pins or root == 0 or mask.bit_count() == 1
               for pins in model.terms for root, mask in model.groups.items())
    count = sum(1 << sum(len(group) for (a, b), group in data.items() if not (s >> a & s >> b & 1))
                for s in words(3))
    assert model.direct_score([(1, 1)]*names, 101) == count % 101
    return names, len(printed), count


def padded_tests(rng):
    a = (1, 2, 3)
    empty = [forbid((1, 2, 3 if i & 1 else 4), i) for i in range(8)]
    grid, _, _, _, grid_names = grid_family(3, 1, 1)
    cases = [([a], 3, 1, 3), (zero_pad_rows(a), 3, 1, 0),
             (grid, len(grid_names), 1, 3), (empty, 4, 3, 4)]
    receipts = []
    for rows, n, join, budget in cases:
        total = (n+16)**3
        prime = 32*(n+16)+1
        while any(prime % d == 0 for d in range(3, isqrt(prime)+1, 2)):
            prime += 2
        assert prime**3 >= 32**3*total
        raw = ternary_padded_formula(rows, n, total, join)
        assert max(Counter(abs(v) for row in raw for v in row).values()) <= 8
        names = list(range(1, total+1))
        weights = {}
        for v in names:
            r = rng.randrange(prime+1)
            weights[v] = (1, r) if r < prime else (0, 1)
        core = sum(prod(weights[i][bit] for i, bit in enumerate(w, 1))
                   for w in product((0, 1), repeat=n) if literal_test(rows, dict(enumerate(w, 1)))) % prime
        expected = core * padding_score(prime, [weights[v] for v in names[n:]]) % prime
        received, labels, activities, _ = scramble(raw, names, weights, rng)
        answer = padded_cross_score(received, [labels[v] for v in names[:n]], activities, prime, budget, 0)
        assert answer == expected
        receipts.append((total, prime, answer))
    assert receipts[-1][2] == 0 and all(v for _, _, v in receipts[:-1])
    return receipts


def main():
    rng = Random(613)
    cases = [([], []), ([], [17])]
    for mask in range(256):
        sites = [5, 17, 61]
        cases.append(([forbid(sites, i) for i in range(8) if mask >> i & 1], sites))
    # The data-cut matrix on two one-hot triples is J_3-I_3, of determinant two.
    differing = [forbid(sites, mask) for sites in ((1, 2, 3), (4, 5, 6))
                 for mask in range(8) if mask.bit_count() != 1]
    for i in range(3):
        h = 1+(i+1) % 3
        differing.extend(((-i-1, -i-4, h), (-i-1, -i-4, -h)))
    cases.append((differing, list(range(1, 7))))
    for n in range(4, 8):
        for _ in range(24):
            sites = rng.sample(range(10, 10*n+10), n)
            rows = [forbid(rng.sample(sites, 3), rng.randrange(8)) for _ in range(rng.randrange(2, 3*n+1))]
            rng.shuffle(sites)
            cases.append((rows, sites))
    checks = [check_small(rows, order, rng) for rows, order in cases]
    cuts, changes = map(sum, zip(*checks))
    assert changes
    print(f"{len(cases)} truth tensors, {cuts} cut-rank checks, {changes} characteristic-dependent profiles")
    interleaved_test()
    print("interleaved cut rank 16, grouped maximum 2")
    print("split grids (sites, clauses, data-cut rank):",
          grid_test(3, 2, 2, rng, True), grid_test(4, 4, 3, rng, True), grid_test(5, 32, 8, rng, False))
    print("compiler clone-cycle control (sites, clauses, witnesses):", compiler_test())
    print("registered signed padded prints (sites, prime, score):", padded_tests(rng))


if __name__ == "__main__":
    main()
