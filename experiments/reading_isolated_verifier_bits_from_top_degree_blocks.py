"""Recover hidden top blocks, compare parity moments, and lift marked native bits."""

from collections import defaultdict
from itertools import combinations
from random import Random

from one_free_and_two_pinned_classes_of_native_clauses import compile_monotone, failed
from one_relative_active_sign_of_an_isolated_native_word import monotone_rows


def indices(bits):
    while bits:
        bit = bits & -bits
        yield bit.bit_length() - 1
        bits ^= bit


def xor_all(values):
    result = 0
    for value in values:
        result ^= value
    return result


def kernel(rows, width):
    basis = {}
    for row in rows:
        while row:
            pivot = (row & -row).bit_length() - 1
            if pivot not in basis:
                basis[pivot] = row
                break
            row ^= basis[pivot]
    result = []
    for j in range(width):
        if j in basis:
            continue
        word = 1 << j
        for pivot in sorted(basis, reverse=True):
            if (word & basis[pivot]).bit_count() % 2:
                word |= 1 << pivot
        result.append(word)
    return result


def coordinates(words, target):
    basis = {}
    for j, word in enumerate(words):
        coeff = 1 << j
        while word & -word in basis:
            pivot, mask = basis[word & -word]
            word ^= pivot
            coeff ^= mask
        if word:
            basis[word & -word] = (word, coeff)
    answer = 0
    while target:
        pivot, mask = basis[target & -target]
        target ^= pivot
        answer ^= mask
    return answer


def multiply(left, right):
    result = set()
    for a in left:
        for b in right:
            result.symmetric_difference_update((a | b,))
    return result


def evaluate(poly, word):
    return sum((word & term) == term for term in poly) % 2


def coefficient(poly, columns):
    """Parity on the selected subspace, term by term via linear systems."""
    width = len(columns)
    parity = 0
    for term in poly:
        forms = [sum(((x >> i) & 1) << j for j, x in enumerate(columns))
                 for i in indices(term)]
        # Count solutions of forms*v = all ones. Augment with a constant
        # coordinate. The kernel must contain one vector with final bit one.
        augmented = [row | (1 << width) for row in forms]
        solutions = kernel(augmented, width + 1)
        parity ^= int(len(solutions) == 1 and bool(solutions[0] >> width))
    return parity


def contractions(row, degree, n):
    matrices = defaultdict(lambda: [0] * n)
    for term in row:
        if term.bit_count() != degree:
            continue
        for p, q in combinations(indices(term), 2):
            matrix = matrices[term ^ (1 << p) ^ (1 << q)]
            matrix[p] ^= 1 << q
            matrix[q] ^= 1 << p
    return matrices.values()


def recover(rows, n, degree):
    assert degree * len(rows) == n
    constraints = set()
    for row in rows:
        for matrix in contractions(row, degree, n):
            for i in range(n):
                for j in range(i, n):
                    equation = sum(1 << (n*t + j) for t in indices(matrix[i]))
                    if i != j:
                        equation ^= sum(1 << (n*t + i) for t in indices(matrix[j]))
                    if equation:
                        constraints.add(equation)
    matrices = kernel(constraints, n * n)
    blocks = [[1 << i for i in range(n)]]
    mask = (1 << n) - 1
    for matrix in matrices:
        matrix_rows = [(matrix >> (i*n)) & mask for i in range(n)]
        pieces = []
        for block in blocks:
            mapped = [sum(((row & x).bit_count() % 2) << i for i, row in enumerate(matrix_rows))
                      for x in block]
            for eigenvalue in (0, 1):
                images = [y ^ (eigenvalue * x) for x, y in zip(block, mapped)]
                eqs = [sum(((im >> k) & 1) << j for j, im in enumerate(images)) for k in range(n)]
                choices = kernel(eqs, len(block))
                if choices:
                    pieces.append([xor_all(block[j] for j in indices(c)) for c in choices])
        blocks = pieces
    assert len(blocks) == len(rows) and all(len(block) == degree for block in blocks)
    mix = [sum(coefficient(row, block) << j for j, block in enumerate(blocks)) for row in rows]
    witness = 0
    for j, block in enumerate(blocks):
        acceptance = {0}
        for i in indices(coordinates(mix, 1 << j)):
            acceptance ^= rows[i]
        for k, direction in enumerate(block):
            value = 1 ^ coefficient(acceptance, block[:k] + block[k+1:])
            witness ^= value * direction
    return witness


def scrambled_forms(n, rng):
    forms = [1 << i for i in range(n)]
    for _ in range(8 * n):
        i, j = rng.sample(range(n), 2)
        forms[i] ^= forms[j]
    return forms


def dense_controls():
    rng = Random(81049)
    for count in (2, 3):
        n = 4 * count
        forms = scrambled_forms(n, rng)
        hidden = rng.randrange(1, 1 << n)
        variables = [{1 << i for i in indices(form)} ^ ({0} if (form & hidden).bit_count() % 2 else set())
                     for form in forms]
        rows = []
        for i in range(count):
            tail = set()
            for j in range(count):
                if i != j:
                    tail ^= multiply({0} ^ variables[4*j], variables[4*j+1])
            top = {0}
            for variable in variables[4*i:4*i+4]:
                top = multiply(top, {0} ^ variable)
            rows.append({0} ^ top ^ multiply(variables[4*i], tail))
        mixed = []
        for combination in scrambled_forms(count, rng):
            row = set()
            for j in indices(combination):
                row ^= rows[j]
            mixed.append(row)
        assert recover(mixed, n, 4) == hidden
        roots = [w for w in range(1 << n) if not any(evaluate(row, w) for row in mixed)]
        assert roots == [hidden]
        print(f"{count} mixed quartics, {n} hidden coordinates, unique witness {hidden}")
    # The formula returns the XOR of three roots, which the verifier rejects.
    assert recover([{3}], 2, 2) == 3 and evaluate({3}, 3)


def difference(poly, direction):
    result = set()
    for monomial in poly:
        support = monomial & direction
        subset = support
        while subset:
            result.symmetric_difference_update((monomial ^ subset,))
            subset = (subset - 1) & support
    return result


def periods(rows, n):
    degree = max(term.bit_count() for row in rows for term in row)
    directions = [1 << i for i in range(n)]
    for j in reversed(range(degree)):
        equations = defaultdict(int)
        for col, direction in enumerate(directions):
            for row_id, row in enumerate(rows):
                for term in difference(row, direction):
                    if term.bit_count() == j:
                        equations[row_id, term] ^= 1 << col
        directions = [xor_all(directions[i] for i in indices(mask))
                      for mask in kernel(equations.values(), len(directions))]
    return {xor_all(directions[i] for i in indices(c)) for c in range(1 << len(directions))}


def local_trace_control():
    # Two hidden bits t, three exterior bits z. The z-dependent local fibers
    # contain either one or three points, with affine XOR in both cases.
    traces = []
    sizes = []
    for z in range(8):
        a, b, flag = z & 1, (z >> 1) & 1, (z >> 2) & 1
        good = [t for t in range(4) if (((t & 1) ^ a) & ((t >> 1) ^ b)) == flag]
        sizes.append(len(good))
        traces.append(xor_all(good))
    assert set(sizes) == {1, 3}
    assert traces == [(3 ^ (z & 3)) for z in range(8)]
    rng = Random(4102)
    forms = scrambled_forms(7, rng)[:5]
    inputs = [{1 << i for i in indices(mask)} for mask in forms]
    cubic = multiply(inputs[0], multiply(inputs[1], inputs[2])) ^ inputs[3]
    second = multiply(inputs[3], inputs[4])
    actual = {a for a in range(128) if all(not difference(f, a) for f in (cubic, second))}
    assert periods([cubic, second], 7) == actual and len(actual) == 4


def four_bit_fixture(x, neg, both, xor):
    u = (neg(xor(x[0], x[2])), xor(x[1], x[0]), xor(x[2], x[3]), neg(x[3]))
    first = xor(neg(both(neg(u[0]), neg(u[1]))), xor(u[2], u[3]))
    second = neg(both(neg(u[2]), neg(u[3])))
    return [xor(first, second), first]


def native_control():
    n = 4
    xs = [{1 << i} for i in range(n)]
    equations = four_bit_fixture(xs, lambda f: f ^ {0}, multiply, set.symmetric_difference)
    witness = recover(equations, n, 2)
    assert [w for w in range(1 << n) if not any(evaluate(f, w) for f in equations)] == [witness]
    ref = 2*n + 1
    gates = []

    def nor(a, b):
        gates.append((a, b))
        return ref + len(gates)

    def neg(a):
        return nor(a, a)

    def both(a, b):
        return nor(neg(a), neg(b))

    def xor(a, b):
        neither = nor(a, b)
        return neg(nor(nor(a, neither), nor(b, neither)))

    first, second = four_bit_fixture(list(range(1, n+1)), neg, both, xor)
    accept = nor(first, second)
    recovered_rows = [set(), set()]
    for word in sorted(range(1 << n), key=int.bit_count):
        if word.bit_count() > 2:
            continue
        wires = [0] + [(word >> i) & 1 for i in range(n)] + [0] * (n + 1)
        for a, b in gates:
            wires.append(int(not (wires[a] or wires[b])))
        for row, wire in zip(recovered_rows, (first, second)):
            if evaluate(row, word) != wires[wire]:
                row.add(word)
    assert recovered_rows == equations and recover(recovered_rows, n, 2) == witness
    marked = ref
    for i in range(1, n+1):
        marked = xor(marked, both(i, n+i))
    logical = []
    for out, (a, b) in enumerate(gates, ref + 1):
        logical += [(a, b, out), (-out, -a, ref), (-out, -b, ref)]
    logical.append((accept, ref, ref))
    marks = [ref, *range(n+1, 2*n+1), marked]
    logical.extend((v, ref, -ref) for v in marks)
    positive, names, links, size = monotone_rows(logical)
    types, raw, copies, packets = compile_monotone(positive, balance=False)
    probes = [copies[row[0]][0] for row in positive[len(logical)-len(marks):len(logical)]]
    assert all(types[p] == 0 for p in probes)
    for h in range(1 << n):
        reference = h % 2
        values = [0] + [(w >> i) & 1 for w in (witness, h) for i in range(n)] + [0]
        for a, b in gates:
            values.append(int(not (values[a] or values[b])))
        logical_word = [(values[abs(lit)] ^ (lit < 0) ^ reference) for lit in names]
        logical_word += [None] * (size - len(names))
        for left, right in links:
            orientation = logical_word[left[0]]
            for side, bit in ((left, orientation), (right, 1-orientation)):
                for i in side:
                    assert logical_word[i] in (None, bit)
                    logical_word[i] = bit
        printed = [None] * len(types)
        for old, sites in copies.items():
            for site in sites:
                printed[site] = logical_word[old]
        for a, b, c, d in packets:
            bit = printed[a] if printed[a] is not None else printed[b]
            assert bit is not None and printed[a] in (None, bit) and printed[b] in (None, bit)
            printed[a] = printed[b] = printed[c] = bit
            printed[d] = (h ^ d) % 2
        assert all(v is not None for v in printed) and not any(failed(row, printed) for row in raw)
        assert [printed[p] ^ reference for p in probes] == [values[v] for v in marks]
        assert printed[probes[-1]] ^ reference == (h & witness).bit_count() % 2
    print(f"All 16 public masks on one {len(raw)}-row native graph, decoded witness {witness}")


if __name__ == '__main__':
    dense_controls()
    local_trace_control()
    native_control()
