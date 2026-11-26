"""Symbolic marked cycles, genuinely used field rows and exact chain minimization."""

from itertools import combinations, product
from random import Random

from cyclic_euler_norms import bits, order
from cyclic_quotient_descent import divide, mul
from cyclotomic_field_tests import degree_field


def span(rows):
    basis, pivots = [], {}

    def reduce(x):
        coordinates = 0
        while x and x.bit_length() in pivots:
            row, label = pivots[x.bit_length()]
            x ^= row
            coordinates ^= label
        return x, coordinates

    for x in rows:
        residual, coefficients = reduce(x)
        if residual:
            pivots[residual.bit_length()] = residual, coefficients ^ (1 << len(basis))
            basis.append(x)

    def locate(x):
        residual, coordinates = reduce(x)
        assert not residual
        return coordinates

    return basis, locate


def marked_cycles():
    edges = [(i, j) for i, j in product(range(3), repeat=2) if i != j]
    degrees = [5, 7, 11, 13, 17, 23]
    assert all(order(p) % d == 0 for p, d in zip([31, 71, 23, 79, 103, 47], degrees))
    fields = [degree_field(d) for d in degrees]
    zero = (0,) * len(edges)

    def expand(terms, options):
        out = set()
        for exponents, marks in terms:
            for i, mark in options:
                new = list(exponents)
                if i is not None:
                    new[i] += 1
                out.symmetric_difference_update([(tuple(new), marks | mark)])
        return out

    poly = {(zero, 0)}
    for index in range(3):
        # On three vertices, exact single in/out degree on two choices is XOR.
        for slot in (0, 1):
            poly = expand(poly, [(e, 0) for e, edge in enumerate(edges) if edge[slot] == index])
    for e in range(6):
        poly = expand(poly, [(None, 0), (e, 0), (e, 1 << e)])
    expected = {sum(1 << edges.index(edge) for edge in cycle) for cycle in [
        [(0, 1), (1, 2), (2, 0)], [(0, 2), (2, 1), (1, 0)]]}
    rng = Random(198)
    trials = 0
    for _ in range(16):
        mo = []
        for f, d in zip(fields, degrees):
            mask = rng.randrange(1 << d) | 1
            def read(a):
                return (a & mask).bit_count() & 1
            cols = [sum(read(f.mul(1 << i, 1 << j)) << j for j in range(d)) for i in range(d)]
            basis, coords = span(cols)
            assert basis == cols
            v = coords(0b11110)
            moments = [read(f.mul(v, 1 << j)) for j in range(5)]
            assert moments == [0, 1, 1, 1, 1]
            mo.append(moments)
        result = set()
        for exponents, marks in poly:
            if all(m[e] for m, e in zip(mo, exponents)):
                result.symmetric_difference_update([marks])
        assert result == expected
        trials += 1
    return trials, len(poly)


def padding_rows():
    # Split and unsplit padding at p=7, with P represented by its own exponent block.
    cyclotomic = (1 << 7) - 1
    P = 1 << 7
    for D in [0b1011, cyclotomic]:
        assert divide(cyclotomic, D)[1] == 0
        formal = [P, P << 1, 1 ^ mul(P, D ^ 3), 1]
        assert formal[0] ^ formal[1] ^ formal[2] ^ formal[3] == mul(P, D)
        assert all(not (a & b & ~1) for a, b in combinations(formal, 2))
    f32 = degree_field(5)
    # Each entry is an element of F32 in one coefficient of 1,W,W^2.
    checks = 0
    for p in range(2, f32.q):
        words = [p, p << 5, 1 ^ p ^ (p << 5), 1]
        for mask in range(1, 16):
            val = 0
            for i in bits(mask):
                val ^= words[i]
            assert (val == 0) == (mask == 15)
            checks += 1
        for x, y, z in product(range(2), repeat=3):
            gx = x * (1 ^ y ^ z ^ (y * z * words[0]))
            gy = y * (1 ^ z ^ (x * z * words[1]))
            gz = z * (1 ^ (x * y * words[2]))
            assert gx ^ gy ^ gz ^ ((1 ^ x) * (1 ^ y) * (1 ^ z)) == 1
    return checks


def apply(row, matrix):
    result = 0
    for i in bits(row):
        result ^= matrix[i]
    return result


def left_minimize(chain):
    previous = [1]
    output = []
    for site, slices in enumerate(chain):
        candidates = [[apply(r, m) for r in previous] for m in slices]
        if site + 1 == len(chain):
            output.append(candidates)
        else:
            previous, coords = span(row for m in candidates for row in m)
            output.append([[coords(r) for r in m] for m in candidates])
    return output


def transpose_reverse(chain):
    states = [len(site[0]) for site in chain] + [1]
    result = []
    for i in reversed(range(len(chain))):
        result.append([[sum(((row >> j) & 1) << k for k, row in enumerate(m))
                        for j in range(states[i + 1])] for m in chain[i]])
    return result


def minimize(chain):
    return transpose_reverse(left_minimize(transpose_reverse(left_minimize(chain))))


def dense(chain):
    out = set()
    for labels in product(*(range(len(site)) for site in chain)):
        current = 1
        for site, label in zip(chain, labels):
            current = apply(current, site[label])
        if current:
            out.add(labels)
    return out


def kron(a, b, width):
    return sum(b << (i * width) for i in bits(a))


def chain_product(first, second, fields):
    r = [len(t[0]) for t in second] + [1]
    output = []
    for i, (x, y, f) in enumerate(zip(first, second, fields)):
        d = len(x)
        rows = len(x[0]) * len(y[0])
        slices = [[0] * rows for _ in range(d)]
        for a, b in product(range(d), repeat=2):
            packet = [kron(u, v, r[i + 1]) for u in x[a] for v in y[b]]
            for c in bits(f.mul(1 << a, 1 << b)):
                slices[c] = [v ^ w for v, w in zip(slices[c], packet)]
        output.append(slices)
    return output


def check_chains():
    degrees = [3, 5, 7]
    fields = [degree_field(d) for d in degrees]
    rng = Random(726)
    checks = 0
    def random_chain():
        rank = [1, 3, 3, 1]
        return [[[rng.randrange(1 << rank[i + 1]) for _ in range(rank[i])]
                 for _ in range(d)] for i, d in enumerate(degrees)]

    for trial in range(12):
        a = random_chain()
        b = random_chain() if trial % 2 else a
        raw = chain_product(a, b, fields)
        direct = set()
        for u, v in product(dense(a), dense(b)):
            coeffs = [list(bits(f.mul(1 << i, 1 << j))) for f, i, j in zip(fields, u, v)]
            direct.symmetric_difference_update(product(*coeffs))
        reduced = minimize(raw)
        assert direct == dense(raw) == dense(reduced)
        for cut in (1, 2):
            suffixes = list(product(*(range(i) for i in degrees[cut:])))
            rows = [sum(1 << j for j, suf in enumerate(suffixes) if pre + suf in direct)
                    for pre in product(*(range(i) for i in degrees[:cut]))]
            assert len(span(rows)[0]) == len(reduced[cut][0])
            checks += 1
    return checks


if __name__ == "__main__":
    trials, terms = marked_cycles()
    print(f"{trials} product functionals on two formal Hamiltonian monomials ({terms} input terms), "
          f"{padding_rows()} top-row subsums, {check_chains()} exact product flattenings")
