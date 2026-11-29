"""Exercise average prediction, exact-line decoding and perfect-matching interpolation separately."""

from collections import Counter
from itertools import permutations, product
from math import prod
from random import Random

from average_and_pointwise_projective_support import (
    DirectionBudgetExceeded, affine_core_count, coefficient_from_values, compiled_flow_core,
    matching_residue, permanent_from_pointwise_bits, predict_signed_padded_bit, printed_edge_support,
    permanent_host, registered_moduli, registered_prime, residue_from_pointwise_bits,
)
from check_input_pivots_for_projective_witness_tensors import forbid, literal_test, rank, scramble
from counting_witnesses_from_prime_field_scores import integer_from_residues, padding_score
from typical_projective_scores_of_three_cnf import ternary_padded_formula


UNIQUE = ((-2, 4, -6), (-1, -3, 6), (2, -5, -6), (-2, 3, 6), (-4, 5, -6), (1, -4, 6),
          (-1, 2, 3), (1, -3, 4), (-2, -4, -5), (2, -3, 5), (3, -5, 6), (3, 4, -6))


def test_projective_lines():
    checks, queries = 0, 0
    for p in (2, 3, 5):
        points = [(1, t) for t in range(p)]+[(0, 1)]
        inputs = list(product(points, repeat=3))
        terms = {u: [prod(u[i][w >> i & 1] for i in range(3)) % p for w in range(8)] for u in inputs}
        for tensor in range(256):
            values = {u: sum(t for i, t in enumerate(entries) if tensor >> i & 1) % p
                      for u, entries in terms.items()}
            def nonzero(u):
                nonlocal queries
                queries += 1
                return values[u] != 0
            for u, exact in values.items():
                before = queries
                assert residue_from_pointwise_bits(p, u, nonzero) == exact
                assert queries-before <= 1+3*(p+1)
                checks += 1
    return checks, queries


def check_small_hulls(rng):
    cases = [([forbid((1, 2, 3), v) for v in range(8) if key >> v & 1], [1, 2, 3])
             for key in range(256)]
    for n in range(4, 8):
        for _ in range(20):
            names = rng.sample(range(10, 10*n+20), n)
            clauses = [forbid(rng.sample(names, 3), rng.randrange(8)) for _ in range(rng.randrange(3*n+1))]
            cases.append((clauses, names))
    for rows, order in cases:
        valid = {x for x in range(1 << len(order))
                 if literal_test(rows, {v: x >> i & 1 for i, v in enumerate(order)})}
        count, word, _ = affine_core_count(rows, order, len(order))
        assert count == len(valid) and ((word is None) if not valid else word in valid)
    assert affine_core_count(UNIQUE, range(1, 7), 6) == (1, 0, 6)
    connected = list(UNIQUE) + [tuple((abs(v)+6)*(1 if v > 0 else -1) for v in row) for row in UNIQUE]
    connected.append((1, 4, -7))
    assert max(Counter(abs(v) for row in connected for v in row).values()) == 8
    assert affine_core_count(connected, range(1, 13), 12) == (1, 0, 12)
    try:
        affine_core_count(connected, range(1, 13), 11)
    except DirectionBudgetExceeded:
        pass
    else:
        raise AssertionError("the input retained all twelve non-affine directions")
    return len(cases)


def flows(vertices, edges, charges):
    masks = [sum(1 << e for e, pair in enumerate(edges) if v in pair) for v in range(vertices)]
    return [w for w in range(1 << len(edges))
            if all((w & mask).bit_count() % 2 == b for mask, b in zip(masks, charges))]


def prism(h):
    edges = [(i, h+i) for i in range(h)] + [
        (start+i, start+(i+1) % h) for start in (0, h) for i in range(h)]
    rows = [forbid([e+1 for e, ends in enumerate(edges) if v in ends], mask)
            for v in range(2*h) for mask in range(8) if mask.bit_count() % 2 != 1]
    return edges, rows


def prism_controls():
    for h in (3, 4, 6, 11):
        edges, rows = prism(h)
        assert affine_core_count(rows, range(1, 3*h+1), 0)[0] == 1 << (h+1)
        if h >= 4:
            restricted = rows+[(1, 2, 3)]
            count, word, directions = affine_core_count(restricted, range(1, 3*h+1), 3)
            assert directions == 3 and count == 7*(1 << (h-2))
            assert literal_test(restricted, {i+1: word >> i & 1 for i in range(3*h)})
        if h <= 4:
            valid = set(flows(2*h, edges, [1]*(2*h)))
            matrix = [[int(a | (b << h) in valid) for b in range(1 << (2*h))] for a in range(1 << h)]
            assert rank(matrix, 5) == 1 << (h-1)
        if h == 6:
            compiled, n, _, _ = compiled_flow_core(2*h, edges, [1]*(2*h))
            assert affine_core_count(compiled, range(1, n+1), 0)[0] == 128
    return (4, 8, 32, 1024)


def graph_matchings(n, edges):
    """Branch on the partner of the least available vertex, independently of parity tests."""
    adjacent = [sum(1 << (w if v == a else a) for a, w in edges if v in (a, w)) for v in range(n)]
    memo = {0: 1}
    def count(mask):
        if mask not in memo:
            v = (mask & -mask).bit_length()-1
            left = mask ^ (1 << v)
            eligible = left & adjacent[v]
            result = 0
            while eligible:
                one = eligible & -eligible
                result += count(left ^ one)
                eligible ^= one
            memo[mask] = result
        return memo[mask]
    return count((1 << n)-1)


def support_of(words, prime):
    def test(points):
        return sum(prod(pair[x >> i & 1] for i, pair in enumerate(points)) for x in words) % prime != 0
    return test


def fixed_host_words(side):
    words = []
    for free in range(1 << (side-1)**2):
        cross = [[0]*side for _ in range(side)]
        for i in range(side-1):
            for j in range(side-1):
                cross[i][j] = free >> (i*(side-1)+j) & 1
            cross[i][-1] = 1 ^ (sum(cross[i]) % 2)
        for j in range(side):
            cross[-1][j] = 1 ^ (sum(r[j] for r in cross) % 2)
        bits = [b for row in cross for b in row]
        for boundary in cross + list(zip(*cross)):
            previous = 0
            for pos in range(2*side-1):
                port = boundary[pos//2] if pos % 2 == 0 else 0
                fresh = 1 ^ previous ^ port
                if pos == 2*side-2:
                    assert not fresh
                else:
                    bits.append(fresh)
                    previous = fresh
        words.append(sum(bit << j for j, bit in enumerate(bits)))
    return words


def matching_controls(rng):
    permanent_cases = 0
    for side in range(1, 6):
        for _ in range(18):
            matrix = [[rng.randrange(2) for _ in range(side)] for _ in range(side)]
            n, host = permanent_host(side)
            banned = {i*side+j for i, row in enumerate(matrix) for j, bit in enumerate(row) if not bit}
            edges = [edge for i, edge in enumerate(host) if i not in banned]
            assert max((sum(v in e for e in edges) for v in range(n)), default=0) <= 3
            exact = sum(all(matrix[i][v] for i, v in enumerate(sigma)) for sigma in permutations(range(side)))
            assert graph_matchings(n, edges) == exact
            permanent_cases += 1
    assert permanent_from_pointwise_bits([], None) == 1
    host_receipts = []
    for side in (2, 3, 4):
        n, host = permanent_host(side)
        words = fixed_host_words(side)
        boundary = (1 << side**2)-1
        assert len({w & boundary for w in words}) == len({w >> side**2 for w in words}) == len(words)
        assert len(words) == 1 << (side-1)**2
        for v in range(n):
            incident = sum(1 << i for i, e in enumerate(host) if v in e)
            assert all((w & incident).bit_count() % 2 for w in words)
        forbidden = [0, side+1]
        eligible = [w for w in words if not any(w >> e & 1 for e in forbidden)]
        answer = sum(w.bit_count() == n//2 for w in eligible)
        if side <= 3:
            prime = 37
            assert matching_residue(n, len(host), prime, support_of(words, prime), forbidden) == answer
        core, registered, _, _ = compiled_flow_core(n, host, [1]*n)
        assert affine_core_count(core, range(1, registered+1), 0)[0] == len(words)
        host_receipts.append((side, len(words), answer, registered))
    receipts = []
    for n, edges in ((4, [(0, 1), (1, 2), (2, 3), (3, 0)]),
                     (6, [(v, w) for v in range(3) for w in range(3, 6)]),
                     (6, [(v, (v+1) % 6) for v in range(6)]+[(0, 3), (1, 4)])):
        live = flows(n, edges, [1]*n)
        exact = graph_matchings(n, edges)
        for prime in (11, 13, 17):
            assert matching_residue(n, len(edges), prime, support_of(live, prime)) == exact % prime
        core, sites, _, _ = compiled_flow_core(n, edges, [1]*n)
        assert affine_core_count(core, range(1, sites+1), 0)[0] == len(live)
        for extra in (1, 3):
            assert compiled_flow_core(n, edges, [1]*n, extra)[1] == sites+93*extra
        p = registered_prime(sites)
        if n == 4:
            assert matching_residue(n, len(edges), p, support_of(live, p)) == exact
        receipts.append((n, len(edges), sites, p, exact))
    for degree in range(12):
        coeff = [rng.randrange(17) for _ in range(degree+1)]
        values = [sum(c*pow(x, j, 17) for j, c in enumerate(coeff)) % 17 for x in range(degree+1)]
        assert [coefficient_from_values(values, j, 17) for j in range(degree+1)] == coeff
    # Many components make a matching count exceed every single registered modulus.
    repeated = [(6*b+v, 6*b+w) for b in range(16) for v in range(3) for w in range(3, 6)]
    _, repeated_size, _, _ = compiled_flow_core(96, repeated, [1]*96)
    primes = [p for _, p in registered_moduli(repeated_size, len(repeated))]
    huge = 6**16
    assert max(primes) < huge and prod(primes) > (1 << 144)
    assert integer_from_residues(primes, [huge % p for p in primes]) == huge
    return permanent_cases, receipts, host_receipts, primes


def full_registered_controls(rng):
    parity_rows = [forbid((1, 2, 3), i) for i in range(8) if i.bit_count() % 2]
    no_rows = [forbid((1, 2, 3 if i & 1 else 4), i) for i in range(8)]
    examples = [(parity_rows, 3, 1, 0, True), (no_rows, 4, 3, 0, False),
                (list(UNIQUE), 6, 1, 6, True)]
    agreements = []
    for rows, n, join, budget, yes in examples:
        total = (n+16)**3
        names = list(range(1, total+1))
        prime = registered_prime(n)
        printed = ternary_padded_formula(rows, n, total, join)
        signed, labels, _, signs = scramble(printed, names, {v: (1, 1) for v in names}, rng)
        assert predict_signed_padded_bit(signed, labels.values(), budget) == yes
        live = [x for x in range(1 << n) if literal_test(rows, {i+1: x >> i & 1 for i in range(n)})]
        hits = 0
        for _ in range(20):
            received = {labels[v]: ((1, t) if t < prime else (0, 1))
                        for v, t in zip(names, (rng.randrange(prime+1) for _ in names))}
            weights = [received[labels[v]][::signs[v]] for v in names]
            value = sum(prod(weights[i][x >> i & 1] for i in range(n)) for x in live)
            value = value*padding_score(prime, weights[n:]) % prime
            hits += bool(value) == yes
        agreements.append((total, prime, hits))
    # Check the actual canonical adapter and the exact raw truth of every pinned extension.
    n, p = 3, registered_prime(3)
    total = (n+16)**3
    printed = ternary_padded_formula(parity_rows, n, total, 1)
    tail = [i % 2 for i in range(total-n-3)]+[0]*3
    live = []
    for x in range(8):
        bits = [(x >> i) & 1 for i in range(n)]+tail
        if literal_test(printed, dict(enumerate(bits, 1))):
            live.append(x)
    assert live == [0, 3, 5, 6]
    calls = 0
    def literal_bit(prime, rows, u):
        nonlocal calls
        if not calls:
            assert rows == printed
            assert all(pair[b] == 1 and pair[1-b] == 0 for b, pair in zip(tail, u[n:]))
        calls += 1
        return support_of(live, prime)(u[:n])
    oracle = printed_edge_support(p, parity_rows, 3, 1, (1, 2, 3), literal_bit)
    weights = ((1, 2), (1, 3), (1, 5))
    assert residue_from_pointwise_bits(p, weights, oracle) == 32
    return agreements, calls


def main():
    rng = Random(20261129)
    print("pointwise (residues, Boolean calls):", test_projective_lines())
    print("literal affine counts and witnesses:", check_small_hulls(rng))
    print("prism cut ranks:", prism_controls())
    print("matching reductions, graph registrations, CRT primes:", matching_controls(rng))
    print("full signed (N, p, agreements/20), full-print pointwise calls:", full_registered_controls(rng))


if __name__ == "__main__":
    main()
