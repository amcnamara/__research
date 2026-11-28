"""Direct color transfer for all 455 guarded syndromes of a grouped one-selector control."""

from collections import Counter
from decimal import Decimal as D, MAX_EMAX, MIN_EMIN, ROUND_CEILING, ROUND_FLOOR, localcontext
from functools import cache
from itertools import product

from affine_path_uniform_filter import guarded
from check_physical_gate_graph import holds
from check_xor_output_parity_path import small
from interior_selector_marginal import W, bridge, private
from reading_one_affine_path_syndrome import syndrome_word


def add(a, b):
    return [[x+y for x, y in zip(left, right)] for left, right in zip(a, b)]


def mul(a, b):
    columns = tuple(zip(*b))
    return [[sum(x*y for x, y in zip(row, col)) for col in columns] for row in a]


def identity(size):
    return [[D(i == j) for j in range(size)] for i in range(size)]


def matrix_power(matrix, exponent):
    value = identity(len(matrix))
    while exponent:
        if exponent & 1:
            value = mul(value, matrix)
        exponent //= 2
        if exponent:
            matrix = mul(matrix, matrix)
    return value


def positive_power(base, exponent):
    value = D(1)
    while exponent:
        if exponent & 1:
            value *= base
        exponent //= 2
        if exponent:
            base *= base
    return value


def chain(matrices):
    result = identity(len(matrices[0]))
    for m in matrices:
        result = mul(result, m)
    return result


def boundary_matrix(words, clause, dim):
    matrix = [[D(0)]*(2*dim) for _ in range(2*dim)]
    blocks = []
    for z, row in enumerate(words):
        left, right = (z & 1)*dim, (z >> 1)*dim
        block = [[D(0)]*dim for _ in range(dim)]
        for word in row:
            block = add(block, chain([clause((word >> (7*j)) & 127) for j in range(8)]))
        for i, line in enumerate(block):
            for j, weight in enumerate(line):
                matrix[left+i][right+j] = weight
        blocks.append(block)
    return matrix, blocks


def literal_path_blocks(k, copies, repeat, spacer, phase, closed):
    """One physical edge parity pair and the parent, reward and shifted-probe tail."""
    template, private_rows = small(2, {0: 0, 1: 0})
    keyed = dict(zip(template.stage.base.letters, private_rows))
    copy_rows = [keyed[0, s] for s in range(21)]
    out, *helpers = template.work_ids[0]

    @cache
    def letter(control, probe=False):
        table = private(control, probe)
        if closed:
            scale = D(W**(spacer+1)-1)/D(3*W)
            mat = [[D(sum(map(sum, table)))*scale]]
        else:
            connector = [[v//3 for v in row] for row in bridge(spacer, int(probe))]
            mat = [[D(v) for v in row] for row in mul(table, connector)]
        return mat if probe else matrix_power(mat, repeat)

    fixed = {1: 0, 2: 0, 3: phase}
    output = []
    for y in (0, 1):
        assignment = fixed | {out: y}
        factors = [letter(holds(copy_rows[0], assignment))]
        for j, h in enumerate(helpers):
            group = copy_rows[1+5*j:6+5*j]
            choices = [chain([letter(holds(row, assignment | {h: v})) for row in group]) for v in (0, 1)]
            factors.append(add(*choices))
        output.append(chain(factors))
    dim = len(output[0])
    even, odd = identity(dim), [[D(0)]*dim for _ in range(dim)]
    for _ in range(copies):
        even, odd = (add(mul(even, output[0]), mul(odd, output[1])),
                     add(mul(even, output[1]), mul(odd, output[0])))
    parity = (even, odd)
    parent_pins = matrix_power(letter(1), k+1)
    reward = add(letter(1), letter(phase))
    tail = chain([parent_pins, reward, letter(phase, True)])

    return parity, tail


def fixture(rounding, repeat=180000, spacer=4, alternating=False):
    n, k, copies = 8, 455, 24
    nletters = (21*copies*k+k+2)*repeat+1
    old = [(1, 2*a, 3*b) for a, b in product((-1, 1), repeat=2)]
    local_rows = guarded(old, 3, 0)
    defective_rows = guarded([(1, 2, -3), *old[1:]], 3, 0)
    result = {}
    with localcontext() as ctx:
        ctx.prec, ctx.Emax, ctx.Emin, ctx.rounding = 65, MAX_EMAX, MIN_EMIN, rounding
        for closed in (False, True):
            for phase in (0, 1):
                parity, tail = literal_path_blocks(k, copies, repeat, spacer, phase, closed)
                even, odd = parity
                dim = len(even)

                @cache
                def clause(word):
                    return chain([parity[(word >> j) & 1] for j in range(7)])

                for switch in (0, 1):
                    calibration = clause(syndrome_word([(1, 1, 1)], switch))
                    words = [[syndrome_word(local_rows, (u & 1) | (z << 1) | (switch << 3) | ((u >> 1) << 4))
                              for u in range(32)] for z in range(4)]
                    if closed and not alternating:
                        # Sum the homogeneous packet by the Hamming histogram at one fixed boundary.
                        hist = Counter(w.bit_count() for w in words[0])
                        assert all(Counter(w.bit_count() for w in row) == hist for row in words)
                        packet = sum(multiplicity*positive_power(even[0][0], 56-weight)*positive_power(odd[0][0], weight)
                                     for weight, multiplicity in hist.items())
                        value = (2**n)*calibration[0][0]*positive_power(packet, n)*tail[0][0]
                    else:
                        # The six states pair the current shared bit with the actual ternary boundary color.
                        matrix, intact = boundary_matrix(words, clause, dim)
                        if alternating:
                            bad_words = [[syndrome_word(defective_rows, (u & 1) | (z << 1) |
                                                    (switch << 3) | ((u >> 1) << 4))
                                          for u in range(32)] for z in range(4)]
                            bad_matrix, bad = boundary_matrix(bad_words, clause, dim)
                            ring = matrix_power(mul(bad_matrix, matrix), n//2)
                            for roots in range(1 << n):
                                packets = []
                                for i in range(n):
                                    z = ((roots >> i) & 1) | (((roots >> ((i+1) % n)) & 1) << 1)
                                    packets.append((intact if i % 2 else bad)[z])
                                pinned = chain([calibration, *packets, tail])
                                result[phase, switch, closed, roots] = sum(pinned[j][j] for j in range(dim))
                        else:
                            ring = matrix_power(matrix, n)
                        same_bit = [[ring[i][j]+ring[dim+i][dim+j] for j in range(dim)] for i in range(dim)]
                        physical = chain([calibration, same_bit, tail])
                        value = sum(physical[j][j] for j in range(dim))
                    result[phase, switch, closed] = value
        return result, nletters


def run():
    lo, count = fixture(ROUND_FLOOR)
    hi, again = fixture(ROUND_CEILING)
    assert count == again == 41359860001
    with localcontext() as ctx:
        ctx.prec, ctx.Emax, ctx.Emin = 55, MAX_EMAX, MIN_EMIN
        theta = D(3)/D(W**5-1)
        bound = (1+theta)**count
        gains = []
        for b, y in product((0, 1), repeat=2):
            z, e = (b, y, False), (b, y, True)
            assert 0 < lo[z] <= hi[z] < lo[z]*(1+D("1e-48"))
            assert 0 < lo[e] <= hi[e] < lo[e]*(1+D("1e-48"))
            ratio = lo[z]/hi[e]
            assert 1 < ratio <= hi[z]/lo[e] < bound
            gains.append(float(ratio-1))
        cold_hi = hi[0, 0, False]+hi[1, 0, False]
        hot_lo = lo[0, 1, False]+lo[1, 1, False]
        cold_lo = lo[0, 0, False]+lo[1, 0, False]
        hot_hi = hi[0, 1, False]+hi[1, 1, False]
        assert D(2)**-385 < cold_lo/hot_hi <= cold_hi/hot_lo < D(2)**-340
        cold_bits = -(cold_hi/hot_lo).ln()/D(2).ln()
    return count, gains, float(cold_bits)


if __name__ == "__main__":
    print("Represented native letters, four physical gains above their empty terms, minus-log2 cold/hot odds:", run())
