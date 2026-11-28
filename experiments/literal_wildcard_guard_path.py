"""Two exact modular contractions of a complete wildcard guard code in physical order."""

from functools import cache
from itertools import product

from check_physical_gate_graph import holds
from check_xor_output_parity_path import small
from interior_selector_marginal import W, bridge, private
from reading_one_affine_path_syndrome import truth
from wildcard_guard_sources import wildcard_rows


def contraction(prime, closed, phase, repeat=180000, spacer=4, copies=24):
    dim = 1 if closed else 3
    one = tuple(tuple(int(i == j) for j in range(dim)) for i in range(dim))
    zero = tuple((0,)*dim for _ in range(dim))

    def add(a, b):
        return tuple(tuple((v+w) % prime for v, w in zip(r, s)) for r, s in zip(a, b))

    def mul(a, b):
        cols = tuple(zip(*b))
        return tuple(tuple(sum(v*w for v, w in zip(row, col)) % prime for col in cols) for row in a)

    def chain(mats):
        result = one
        for a in mats:
            result = mul(result, a)
        return result

    def power(a, n):
        result = one
        while n:
            if n & 1:
                result = mul(result, a)
            n //= 2
            if n:
                a = mul(a, a)
        return result

    @cache
    def letter(control, probe=False):
        mat = private(control, probe)
        if closed:
            scale = (W**(spacer+1)-1)*pow(3*W, -1, prime) % prime
            mat = ((sum(map(sum, mat))*scale % prime,),)
        else:
            connection = [[v//3 for v in row] for row in bridge(spacer, int(probe))]
            mat = mul(mat, connection)
        return mat if probe else power(mat, repeat)

    template, printed = small(2, {0: 0, 1: 0})
    lookup = dict(zip(template.stage.base.letters, printed))
    rows = [lookup[0, j] for j in range(21)]
    out, *gates = template.work_ids[0]
    work = []
    for value in (0, 1):
        bits = {1: 0, 2: 0, 3: phase, out: value}
        pieces = [letter(holds(rows[0], bits))]
        for j, h in enumerate(gates):
            lines = rows[1+5*j:6+5*j]
            pieces.append(add(*(chain(letter(holds(row, bits | {h: v})) for row in lines) for v in (0, 1))))
        work.append(chain(pieces))
    even, odd = one, zero
    for _ in range(copies):
        even, odd = add(mul(even, work[0]), mul(odd, work[1])), add(mul(even, work[1]), mul(odd, work[0]))
    parity = (even, odd)

    @cache
    def triple(bits):
        return chain(parity[1 ^ ((bits & t).bit_count() % 2)] for t in range(1, 8))

    @cache
    def summed(bits, y):
        a, b, c = ((bits >> j) & 1 for j in range(3))
        return add(*(mul(triple(1-y+2*a+4*h), triple(1-h+2*b+4*c)) for h in (0, 1)))

    n, calibration = 3, 1
    edges = [(0, 1), (1, 2), (2, 0)]
    k = 7*(2*len(wildcard_rows(n, edges, False))+calibration)
    tail = chain((power(letter(1), k+1), add(letter(1), letter(phase)), letter(phase, True)))

    def row_bits(row, old):
        return sum(truth(v, old) << j for j, v in enumerate(row))

    results = {}
    for yes, y in product(range(2), repeat=2):
        clauses = wildcard_rows(n, edges, yes)
        blocks = [clauses[17*i:17*i+16] for i in range(n)]
        cells = [[chain(summed(row_bits(r, w << (3*i)), y) for r in block)
                  for w in range(8)] for i, block in enumerate(blocks)]
        connectors = clauses[16:17*n:17]
        head = power(triple(7*y), calibration)
        totals = [0, 0]
        for old in range(1 << (3*n)):
            start = head
            for i, connector in enumerate(connectors):
                start = chain((start, cells[i][(old >> (3*i)) & 7], summed(row_bits(connector, old), y)))
            for canonical in (False, True):
                result = start
                for j in range(17*n, len(clauses), 2):
                    z = row_bits(clauses[j], old)
                    if canonical:
                        z &= ~1
                    result = chain((result, summed(z, y), summed(z ^ 1, y)))
                result = mul(result, tail)
                totals[canonical] += sum(result[i][i] for i in range(dim))
        results[yes, y] = tuple(z % prime for z in totals)
    return results, (21*copies*k+k+2)*repeat+1


if __name__ == '__main__':
    changed = 0
    for p in (1000000007, 1000000009):
        for b in (0, 1):
            ref, length = contraction(p, True, b)
            full, _ = contraction(p, False, b)
            assert all(a == c for a, c in ref.values())
            changes = [key for key, (a, c) in full.items() if a != c]
            changed += len(changes)
            print(f"p={p} selector={b} changed={changes} true/canonical example={full[1, 1]}", flush=True)
    assert changed > 0
    print(f"{length} physical letters, 16 homogeneous checks, {changed} nonzero modular differences")
