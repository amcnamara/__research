"""Test the seven-name table and two selector improvements without its search.

Enumerate all 7-subsets on 12 names. Compare all strict positive pairs
using a portable C++17 loop. The optional gate test calls only the signed
assembler on our new inputs, with an independent packed interpreter.
"""
from array import array
from base64 import b64decode
from hashlib import sha256
from itertools import combinations
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
from zlib import decompress

FULL = (1 << 18)-1
AXIS = (1 << 9)-1
CYCLE = (0, 1, 4, 3)
SQUARE = sum(1 << i for i in CYCLE)
# One fresh solution at slack 0/1, B absorbing on the mixed residual domain.
# Transpose and negate ONLY this table to obtain a three-change rule.
SHORT = decompress(b64decode(
    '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'
    'VA66k='))
assert sha256(SHORT).hexdigest() == '1107573d2b97a2e6d5a3d862b44d2b510a55e635042bd227ecc131d83aec6c92'


def original():
    from check_eleven_hall_runs_on_two_free_three_by_three_blocks import RAW
    assert sha256(RAW).hexdigest() == 'd463225caf11382545ec9cc261babb7cca12884bb6b1284016ca872a01792830'
    return RAW


def menus():
    # Test cross permissions before examining local labels. Include every
    # overfull rectangle here and in the negative-input check.
    need, named = {}, {}
    for subset in combinations(range(12), 7):
        rows = [i for i in subset if i < 6]
        cols = [i-6 for i in subset if i >= 6]
        if min(rows) < 3 <= max(cols):
            continue
        w = sum(1 << i for i in subset)
        need[w] = sum(1 << (9*(i//3) + 3*(i % 3) + j % 3)
                      for i in rows for j in cols if i//3 == j//3)
        a, b = (w & 7) | (w >> 3 & 56), (w >> 3 & 7) | (w >> 6 & 56)
        assert (a.bit_count() >= 4) != (b.bit_count() >= 4)
        if a.bit_count() == 4 or b.bit_count() == 4:
            key = a if a.bit_count() == 4 else -b
            assert key not in named
            named[key] = w
    assert (len(need), len(named)) == (72, 30)
    return need, named


def decode(data, swap):
    need, named = menus()
    union = [0]*512
    for x in range(512):
        for bits in need.values():
            if not bits & ~x:
                union[x] |= bits
    axis = sorted({z for z in union if z & SQUARE != SQUARE})
    assert len(axis) == 122 and len(data) == 122**2
    index = {z: i for i, z in enumerate(axis)}
    names = array('H')
    for g in range(FULL+1):
        x, y = g & AXIS, g >> 9
        if x & SQUARE == SQUARE:
            label = 27
        elif y & SQUARE == SQUARE:
            label = -27
        else:
            i, j = index[union[x]], index[union[y]]
            byte = data[122*j+i if swap else 122*i+j]
            label = (byte-256 if byte >= 128 else byte)*(-1 if swap else 1)
        w = named[label] if label else 0
        assert (w == 0) == (union[x] == union[y] == 0)
        assert not w or not need[w] & ~g
        names.append(w)
    assert names.itemsize == 2 and names.count(0) == 61009
    corner = [[names[FULL ^ (1 << i) ^ (512 << j)] for j in CYCLE] for i in CYCLE]
    print('Alternating square', [[hex(k) for k in r] for r in corner], flush=True)
    return names


def chain(g, names, ranks):
    path = [g]
    while g:
        for i in range(g.bit_length()):
            if g >> i & 1:
                h = g ^ (1 << i)
                if ranks[g] == ranks[h] + (names[g] != names[h]):
                    path.append(h)
                    g = h
                    break
        else:
            raise AssertionError(path)
    return path


def lift(g, w, returning):
    # Position 6..10 on the diagonal is an individual permission.
    if returning:
        first = w[g & FULL]
    else:
        a = w[g & AXIS]
        b = w[g >> 9 & AXIS]
        first = a or ((b & 7) << 3 | (b >> 6 & 7) << 9 | 7 << 6 if b else 0)
    if first:
        return (first & 63) | (first >> 6 << 11) | (31 << 6)
    for k in range(5):
        if g >> (18+k) & 1:
            i = 6+k
            return (1 << (12+i)) - (1 << i)
    return 0


def validate(g, word):
    if not word:
        return
    assert word.bit_count() == 12
    for i in range(11):
        for j in range(11):
            if not (word >> i & word >> (11+j) & 1):
                continue
            r, s = (i//3 if i < 6 else i-4), (j//3 if j < 6 else j-4)
            assert r >= s
            if r == s:
                contact = (9*r + 3*(i % 3) + j % 3 if i < 6 else 12+i)
                assert g >> contact & 1


def gates(names, ranks, returning):
    from check_a_return_saving_one_inversion_on_twenty_three_permissions import assemble
    (program, out, inverse, _), _ = assemble(names, ranks, 5, returning)
    if returning:
        path = chain(FULL, names, ranks)
    else:
        local = chain(AXIS, names, ranks)
        path = [m | AXIS << 9 for m in local] + [m << 9 for m in local[1:]]
    samples = [m | (31 << 18) for m in path]
    samples.extend((32-(2 << k)) << 18 for k in range(5))
    assert len(samples) == 24 and samples[-1] == 0
    # Also test each square corner for all 32 suffixes, negatives and
    # the first return exhibited by the original serialized table.
    samples.extend((FULL ^ (1 << i) ^ (512 << j)) | z << 18
                   for i in CYCLE for j in CYCLE for z in range(32))
    samples.extend(range(0, 1 << 23, 16381))
    samples.extend([0x3fffc, 0x3fdfc, 0x3ffef, 0x3ff6f, 0x3fb6f])
    packed = [sum((m >> b & 1) << j for j, m in enumerate(samples)) for b in range(23)]
    universe = (1 << len(samples))-1
    nots = []
    for op, a, b in zip(program.ops, program.left, program.right, strict=True):
        if op == 2:
            nots.append(len(packed))
            value = packed[a] ^ universe
        elif op == 8:
            value = packed[a] & packed[b]
        elif op == 14:
            value = packed[a] | packed[b]
        else:
            assert op in (0, 1)
            value = universe*op
        packed.append(value)
    assert nots == program.inversions and len(nots) == 5-returning

    def read(i, wires):
        return sum((packed[x] >> i & 1) << k for k, x in enumerate(wires))

    starts = []
    for i, g in enumerate(samples):
        y = read(i, out)
        assert y == lift(g, names, returning)
        assert read(i, inverse) == (y ^ ((1 << 22)-1) if y else 0)
        validate(g, y)
        if i < 24 and y and (not i or y != read(i-1, out)):
            starts.append(read(i, nots))
    assert len(starts) == len(set(starts)) == 17-returning
    print('Paid inversions', len(nots), 'gates incl. constants', len(program.ops),
          'test inputs', len(samples), 'starting signatures', starts, flush=True)


def main():
    loop = Path(__file__).with_name('compare_all_positive_subsets_of_two_ordered_hall_blocks.cpp')
    with TemporaryDirectory() as tmp:
        exe = Path(tmp)/'run'
        run(['c++', '-std=c++17', '-O3', str(loop), '-o', str(exe)], check=True)
        for data, swap, high, low in [(original(), False, 10, 2), (SHORT, False, 4, 2),
                                      (SHORT, True, 3, 1)]:
            names = decode(data, swap)
            ranks = run([str(exe), str(high), str(low)], input=names.tobytes(),
                        capture_output=True, check=True)
            print(ranks.stderr.decode(), end='', flush=True)
            assert len(ranks.stdout) == len(names)
            if high == 10:
                assert [names[g] for g in (FULL, 0x3fffc, 0x3fdfc)] == [0xfb, 0x7d8, 0x1be]
                gates(names, ranks.stdout, False)
            gates(names, ranks.stdout, True)


if __name__ == '__main__':
    main()
