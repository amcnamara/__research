"""Contract the 174,720-edge three-quarter prefix at the level of its private trit matrices."""

from decimal import Decimal as D, MAX_EMAX, MIN_EMIN, ROUND_CEILING, ROUND_FLOOR, localcontext
from functools import cache
from itertools import product

from first_parity_at_an_interior_matching_prefix import padded_prefix, tail_inventory
from literal_guarded_quartet_transfer import add, chain, literal_path_blocks, matrix_power, positive_power
from reading_one_affine_path_syndrome import corner_clause, syndrome_word


def table_sum(parity, allowed):
    matrices = [chain([parity[z] for z in word]) for word in allowed]
    result = matrices[0]
    for matrix in matrices[1:]:
        result = add(result, matrix)
    return result


def native_sectors(rows, rounding):
    inst = padded_prefix(rows)
    k, repeat, copies, spacer = 42*len(inst.clauses), 180000, 24, 4
    letters = (21*copies*k+k+2)*repeat+1
    tail = tail_inventory(inst.clauses, inst.cut)
    result = {}
    with localcontext() as ctx:
        ctx.prec, ctx.Emax, ctx.Emin, ctx.rounding = 90, MAX_EMAX, MIN_EMIN, rounding
        for closed, phase in product((False, True), (0, 1)):
            parity, parent_reward_probe = literal_path_blocks(k, copies, repeat, spacer, phase, closed)
            dim = len(parity[0])
            six = [matrix_power(mat, 6) for mat in parity]

            @cache
            def clause(literal_truth):
                word = syndrome_word([(1, 2, 3)], literal_truth)
                return chain([six[(word >> j) & 1] for j in range(7)])

            @cache
            def helpers(y, a, b, c):
                choices = [chain([clause((1-y)+2*a+4*d), clause((1-d)+2*b+4*c)]) for d in (0, 1)]
                return add(*choices)

            # This legal grouped layout orders entire tail edge gadgets by their retained formula table.
            common_tail = chain([
                matrix_power(table_sum(parity, ((0, 0, 0), (1, 1, 1))), 7*tail.triples),
                matrix_power(table_sum(parity, ((1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 1))), 4*tail.triples),
                matrix_power(table_sum(parity, ((0, 0), (1, 1))), tail.agreements),
                matrix_power(table_sum(parity, ((1, 0), (0, 1))), tail.oppositions),
                matrix_power(add(*parity), tail.unused),
            ])
            for y in (0, 1):
                calibration = matrix_power(clause(7*y), len(inst.old)//32)
                value = D(0)
                for values in product((0, 1), repeat=3):
                    x = dict(zip((1, 2, 3), values)) | {inst.switch: y}
                    packet = [helpers(y, *(x[abs(lit)] != (lit < 0) for lit in row)) for row in rows]
                    core = matrix_power(chain(packet), inst.repeats)
                    forced = [parity[int(x[abs(lit)] == (lit < 0))] for lit in tail.crossing]
                    ring = chain([calibration, core, common_tail, *forced, parent_reward_probe])
                    value += sum(ring[j][j] for j in range(dim))
                result[closed, phase, y] = value
    return result, k, letters


def check():
    corners = tuple(corner_clause(c, 0) for c in range(8))
    exponents, gains = [], []
    for yes, rows in ((False, corners), (True, (corners[1], *corners[1:]))):
        lo, k, letters = native_sectors(rows, ROUND_FLOOR)
        hi, again, again_letters = native_sectors(rows, ROUND_CEILING)
        assert k == again == 174720 and letters == again_letters == 15882048360001
        with localcontext() as ctx:
            ctx.prec, ctx.Emax, ctx.Emin = 80, MAX_EMAX, MIN_EMIN
            ctx.rounding = ROUND_CEILING
            upper_gain = positive_power(1+D(3)/D(1024**5-1), letters)
            for phase, y in product((0, 1), repeat=2):
                physical, closed = (False, phase, y), (True, phase, y)
                assert 0 < lo[physical] <= hi[physical] < lo[physical]*(1+D('1e-60'))
                assert 0 < lo[closed] <= hi[closed] < lo[closed]*(1+D('1e-60'))
                assert lo[physical] > hi[closed] and hi[physical]/lo[closed] < upper_gain
                gains.append(float(lo[physical]/hi[closed]-1))
            good = int(yes)
            ctx.rounding = ROUND_FLOOR
            lower = [lo[False, 0, y]+lo[False, 1, y] for y in (0, 1)]
            ctx.rounding = ROUND_CEILING
            upper = [hi[False, 0, y]+hi[False, 1, y] for y in (0, 1)]
            exponent = int((lower[good]/upper[1-good]).ln()/D(2).ln())
            assert lower[good] > positive_power(D(2), exponent)*upper[1-good]
            ctx.rounding = ROUND_FLOOR
            assert upper[good] < positive_power(D(2), exponent+1)*lower[1-good]
            exponents.append(exponent)
            assert exponent > 64*256*len(rows)
    assert exponents == [292702, 146496]
    return k, letters, exponents, min(gains), max(gains)


if __name__ == '__main__':
    print("Path edges, private letters, physical floor log2 correct odds on NO/YES and sector gains", check())
