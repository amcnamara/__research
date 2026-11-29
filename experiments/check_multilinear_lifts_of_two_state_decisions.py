"""Check the canonical polynomial off the cube and the distinct width conventions."""

from contextlib import redirect_stdout
from fractions import Fraction
from io import StringIO
from itertools import product
from math import comb
from random import Random

from check_reversible_grid_decision_ranks import force_formula
from multilinear_lifts_of_two_state_decisions import (
    cnf_scan, cnf_sign_restriction, decision, early_exit_lift, early_exit_strata,
    reversible_pair_sum, strict_lift, strict_pieces, two_register_cnf,
)


def interpolation(values, point):
    """Recursive multilinear interpolation, in the original named-bit order."""
    table = list(values)
    for x in point:
        table = [a+(b-a)*x for a, b in zip(table[::2], table[1::2])]
    return table[0]


def gf4_product(a, b):
    value = (a if b & 1 else 0) ^ (a << 1 if b & 2 else 0)
    return value ^ 7 if value & 4 else value


def gf4_check(circuit, output, truth, point):
    values = []
    for op, left, right in circuit.nodes:
        if op == 'input':
            value = point[left]
        elif op == 'constant':
            value = left
        elif op == '*':
            value = gf4_product(values[left], values[right])
        else:
            value = values[left] ^ values[right]
        values.append(value)
    table = list(truth)
    for x in point:
        table = [a ^ gf4_product(a ^ b, x) for a, b in zip(table[::2], table[1::2])]
    assert table[0] == values[output]


def support_check(circuit):
    supports = []
    for op, left, right in circuit.nodes:
        if op == 'input':
            mask = 1 << left
        elif op == 'constant':
            mask = 0
        else:
            if op == '*':
                assert not (supports[left] & supports[right])
            mask = supports[left] | supports[right]
        supports.append(mask)


def test_program(sites, prog, start, points, early=False):
    compiler = early_exit_lift if early else strict_lift
    c, out = compiler(sites, prog, start)
    truth = [decision(sites, prog, word, start) for word in range(1 << sites)]
    support_check(c)
    if not early:
        forest, pieces = strict_pieces(sites, prog, start)
        assert len(pieces) <= sites+1 and len(forest.catalog) <= 3*sites+1
        for word, value in enumerate(truth):
            found = [p for p in pieces if all((word & m).bit_count() % 2 == rhs for m, rhs in p.equations)]
            assert len(found) == 1
            p, = found
            assert ((word & p.parity).bit_count() % 2) ^ p.constant == value
    else:
        strata = list(early_exit_strata(sites, prog, start))
        segments = 1+sum(any(max(node[1:]) >= 2 for node in layer) for layer in prog)
        assert len(strata) <= 4**segments*comb(sites+segments, segments)
        occupancy = [0]*len(truth)
        for graph, parities in strata:
            hits = [w for w in range(len(truth))
                    if all((w & m).bit_count() % 2 == rhs for m, rhs in graph+parities)]
            assert hits
            for w in hits:
                occupancy[w] += 1
        assert occupancy == truth
    for point in points:
        value = interpolation(truth, point)
        assert c.evaluate(out, point) == value
        if all(type(x) is int for x in point):
            for prime in (2, 3, 101):
                assert c.evaluate(out, point, prime) == value % prime
    gf4_check(c, out, truth, [(i % 3)+1 for i in range(sites)])
    return len(truth)


def shared_programs():
    nodes = list(product(range(2), range(2), range(2)))
    layers = list(product(nodes, repeat=2))
    count = 0
    for a, b in product(layers, repeat=2):
        count += test_program(2, (a, b), 0, ((-2, 3), (3, 5)))
    rng = Random(38419)
    long_checks = 0
    for sites in (1, 3, 5, 8, 13):
        for i in range(28 if sites < 10 else 3):
            def node():
                return rng.randrange(sites), rng.randrange(2), rng.randrange(2)
            layers = tuple((node(), node()) for _ in range(2+i))
            count += test_program(sites, layers, i % 2,
                                  (tuple(Fraction(2*j-3, 5) for j in range(sites)),))
    sites = 7
    long_program = tuple(((i % sites, 0, 1), (i % sites, 1, 0)) for i in range(50_001))
    long_checks += test_program(sites, long_program, 1, ((-1, 2, 0, 3, -2, 5, 7),))
    return count, long_checks


def early_programs():
    rng = Random(147713)
    count = 0
    for sites in (2, 4, 6):
        for run in range(35):
            layers = []
            for _ in range(1+run % 5):
                for _ in range(rng.randrange(3)):
                    layers.append(tuple((rng.randrange(sites), rng.randrange(2), rng.randrange(2))
                                        for _ in range(2)))
                layers.append(tuple((rng.randrange(sites), rng.randrange(4), rng.randrange(4))
                                    for _ in range(2)))
            count += test_program(sites, tuple(layers), run % 2, (tuple(2+i for i in range(sites)),), True)
    return count


def matrix_program(matrix, size):
    layers = []
    for i in reversed(range(size)):
        gates = [((size+j, 0, 1), (size+j, 1, 0))
                 for j in range(size) if matrix >> (i*size+j) & 1]
        layers.extend(gates)
        layers.append(((i, 0, 0), (i, 0, 1)))
        layers.extend(gates)
    return tuple(layers)


def matrix_control():
    masks = set()
    for matrix in range(512):
        program = matrix_program(matrix, 3)
        c, out = strict_lift(6, program)
        truth = []
        for word in range(64):
            first = next((i for i in range(3) if not word >> i & 1), None)
            expect = 0 if first is None else ((matrix >> (3*first)) & (word >> 3) & 7).bit_count() % 2
            assert decision(6, program, word) == expect
            truth.append(expect)
        point = (-1, 2, 3, 4, -6, 2)
        assert c.evaluate(out, point) == interpolation(truth, point)
        masks.add(tuple(truth))
    assert len(masks) == 512
    return 64*len(masks)


def separator_test():
    truth = [int(bool(w & 3) and bool(w & 12)) for w in range(16)]
    restrictions = 0
    for mask in range(1, 16):
        if mask.bit_count() > 2:
            continue
        for rhs in (0, 1):
            words = [w for w in range(16) if (w & mask).bit_count() % 2 == rhs]
            assert not any(all((w & lin).bit_count() % 2 ^ c == truth[w] for w in words)
                           for lin in range(16) for c in (0, 1))
            restrictions += 1
    return restrictions


def affine_cover_control():
    """Enumerate every affine subspace on six bits, independently of any program."""
    n = 6
    cube = frozenset(range(1 << n))
    current = {frozenset({0})}
    total = largest = 0
    accepted = {w for w in cube if all(w & (3 << i) for i in range(0, n, 2))}
    occupied = [sum((w >> i) & 3 == 3 for i in range(0, n, 2)) for w in range(1 << n)]
    while current:
        following = set()
        for subspace in current:
            remaining = set(cube)
            while remaining:
                offset = min(remaining)
                coset = frozenset(offset ^ v for v in subspace)
                remaining.difference_update(coset)
                total += 1
                if coset <= accepted:
                    largest = max(largest, len(coset))
                residuals = [sum(occupied[w] % 3 == r for w in coset) for r in range(3)]
                a, b, c = residuals
                assert a*a+b*b+c*c-a*b-a*c-b*c <= 7**(n//2)
                assert abs(sum((-1)**occupied[w] for w in coset)) <= 2**(n//2)
                if offset:
                    following.add(coset | subspace)
        current = following
    assert len(accepted) == 27 and largest == 8 and total == 26387
    for m in range(16, 300):
        segments = m//16
        assert 4**segments*comb(2*m+segments, segments)*2**m < 3**m
    return total


def permutation_controls():
    checks = 0
    for pairs in range(1, 7):
        for modulus in (3, 4):
            prog = reversible_pair_sum(pairs, modulus)
            assert len(prog) == 4*pairs
            for layer in prog:
                assert all(set(col) == set(range(modulus)) for col in list(zip(*layer))[1:])
            for word in range(4**pairs):
                state = 0
                for layer in prog:
                    site, low, high = layer[state]
                    state = high if word >> site & 1 else low
                true = sum((word >> (2*i)) & 3 == 3 for i in range(pairs))
                assert state == (2*true) % modulus
                checks += 1
    return checks


def bitsliced_scan(program, variables, all_words, width):
    states = [0, all_words]+[0]*(width-2)
    for layer in program:
        new = [0]*width
        for state, (site, low, high) in enumerate(layer):
            if low < width:
                new[low] |= states[state] & (all_words ^ variables[site])
            if high < width:
                new[high] |= states[state] & variables[site]
        states = new
    return states[1]


def printed_controls():
    with redirect_stdout(StringIO()):
        import tensor_read_twice as fixture
    names = {v: i+1 for i, v in enumerate(sorted(fixture.occurrences))}
    rows = tuple(tuple(names[v] for v in clause) for clause in fixture.clauses)
    sites = len(names)
    total = 1 << sites
    all_words = (1 << total)-1
    bits = [(all_words//((1 << (1 << i))+1)) << (1 << i) for i in range(sites)]
    target = all_words
    for row in rows:
        sat = 0
        for v in row:
            sat |= bits[v-1]
        target &= sat
    for early, width in ((False, 3), (True, 2)):
        scan = cnf_scan(rows, early)
        assert len(scan) == sum(map(len, rows))
        assert bitsliced_scan(scan, bits, all_words, width) == target
    weighted, out = two_register_cnf(sites, rows)
    # On Boolean words subtraction is XOR in characteristic two, multiplication is AND.
    vector = []
    for op, a, b in weighted.nodes:
        if op == 'constant':
            value = all_words if a else 0
        elif op == 'input':
            value = bits[a]
        elif op == '*':
            value = vector[a] & vector[b]
        else:
            value = vector[a] ^ vector[b]
        vector.append(value)
    assert vector[out] == target
    rng = Random(42991)
    printed = 0
    for word in [0, total-1]+[rng.randrange(total) for _ in range(196)]:
        clauses, extension = cnf_sign_restriction(sites, rows, word)
        assert force_formula(clauses, sites) == (extension if (target >> word) & 1 else None)
        printed += len(clauses)
    # In the ordinary arithmetic register program x is reread, making a genuine off-cube discrepancy.
    repeated = ((1, 2), (1, -2))
    ordinary, out = two_register_cnf(2, repeated)
    assert ordinary.evaluate(out, (2, 3)) == -4
    lift, out = early_exit_lift(2, cnf_scan(repeated, early=True), start=1)
    assert lift.evaluate(out, (2, 3)) == 2
    return total, target.bit_count(), printed


if __name__ == '__main__':
    strict, long_checks = shared_programs()
    early = early_programs()
    matrices = matrix_control()
    restrictions = separator_test()
    flats = affine_cover_control()
    permutations = permutation_controls()
    words, accepting, printed = printed_controls()
    print(f"{strict} strict and {early} early-exit decision words, including off-cube rational "
          f"and GF(4) interpolation. {long_checks} words after 50,001 rereads.")
    print(f"{matrices} matrix-family decisions and {restrictions} nonaffine halfspaces. "
          f"{words} tensor-fixture words ({accepting} accepted) checked on all three programs, "
          f"and {printed} proper signed SAT rows.")
    print(f"{flats} affine subspaces tested on three disjoint ORs and both pair-sum bounds; "
          f"maximal contained size 8 of 27. {permutations} reversible ternary/quaternary decisions.")
