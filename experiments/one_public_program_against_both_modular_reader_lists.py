"""A shared public program and two different output requests.

The bounded circuit control uses one prime per reader. All readers can see
the whole input. The mixed-modulus answer and the exact trial reader are
positive controls. This small test exhausts the programs. The asymptotic
dimension estimate uses more symbols per block.
"""

from collections import Counter
from itertools import product
from types import SimpleNamespace

from deleting_the_least_supported_sat_prefix_index import satisfies
from testing_public_index_bits_in_signed_pruning import (
    HashBody, parse, public_rows, read_source, solutions, verify as physical,
)


def answers(data):
    return tuple((sum(a) % 2) ^ (sum(b) % 3) for a, b in data)


def reply(data, j, earlier):
    """No voter gets the current true bit. Normalize out the public sign."""
    assert len(earlier) == j
    a, b = data[j]
    prior = earlier[0] if earlier else 0
    two = (sum(a)+sum(b)) % 2
    alt_two = two ^ prior ^ (sum(sum(x) for x, _ in data) % 2)
    three = int(sum(a) % 3 == 1) ^ int(sum(b) % 3 == 1)
    alt_three = three ^ prior ^ int(sum(sum(y) for _, y in data) % 3 == 2)
    return two, three, alt_two, alt_three


def readers(data):
    target = answers(data)
    assert all(x in (0, 1) for x in target)
    return tuple(zip(*(reply(data, j, target[:j]) for j in range(2))))


def direct(data, j):
    """Two kinds of modular gates are enough on the entire family."""
    a, b = data[j]
    return (sum(a) % 2) ^ int(sum(b) % 3 == 1)


def source():
    clauses = set()

    def add(*row):
        assert len(set(map(abs, row))) == len(row)
        if len(row) < 3:
            spare = next(i for i in (1, 2, 3) if i not in map(abs, row))
            add(*row, spare)
            add(*row, -spare)
        else:
            clauses.add(tuple(sorted(row, key=abs)))

    def xor(a, b, c):
        for x, y in product(range(2), repeat=2):
            add(-a if x else a, -b if y else b, c if x ^ y else -c)

    def trit(i):
        add(i, i+1, i+2)
        add(-i, -(i+1))
        add(-i, -(i+2))
        add(-(i+1), -(i+2))

    # Per block the first nine names are inputs. The last four are the
    # two binary parity wires, the allowed ternary result and their XOR.
    for j in (0, 1):
        a = 1+13*j
        xor(a, a+1, a+9)
        xor(a+9, a+2, a+10)
        trit(a+3)
        trit(a+6)
        for u, v in product(range(3), repeat=2):
            forbid = (-(a+3+u), -(a+6+v))
            y = (u+v) % 3
            if y == 2:
                add(*forbid)
            else:
                add(*forbid, a+11 if y else -(a+11))
        xor(a+10, a+11, a+12)
        add(-(27+j), -(a+12), 29)
        add(-(27+j), a+12, -29)
    add(27, 28)
    add(-27, -28)
    return tuple(sorted(clauses))


def parameter(data, j):
    units = []
    for k, (a, b) in enumerate(data):
        raw = a+tuple(int(y == h) for y in b for h in range(3))
        units += [(1 << (1+13*k+h)) | v for h, v in enumerate(raw)]
    units += [(1 << (27+h)) | (h == j) for h in range(2)]
    return tuple(units)


def read(units):
    raw = {mask.bit_length()-1: mask & 1 for mask in units}
    assert len(raw) == 20 and all((v >> 1).bit_count() == 1 for v in units)
    data = []
    for k in (1, 14):
        block = tuple(raw[i] for i in range(k, k+9))
        assert sum(block[3:6]) == sum(block[6:9]) == 1
        data.append((block[:3], (block[3:6].index(1), block[6:9].index(1))))
    assert raw[27]+raw[28] == 1
    return tuple(data), raw[28]


def assigned(data, j):
    mask = sum((row & 1) << (row.bit_length()-2) for row in parameter(data, j))
    for k, (a, b) in enumerate(data):
        aux = (a[0] ^ a[1], sum(a) % 2, sum(b) % 3, answers(data)[k])
        mask |= sum(x << (9+13*k+i) for i, x in enumerate(aux))
    return mask | (answers(data)[j] << 28)


def census():
    blocks = [(a, b) for a in product(range(2), repeat=3)
              for b in product(range(3), repeat=2) if sum(b) % 3 < 2]
    counts, hist = Counter(), Counter()
    good = []
    cnf = source()
    for data in product(blocks, repeat=2):
        y = answers(data)
        preds = readers(data)
        for j in (0, 1):
            units = parameter(data, j)
            assert read(units) == (data, j)
            pins = [u.bit_length()-1 if u & 1 else 1-u.bit_length() for u in units]
            w, = solutions(cnf, 29, pins)
            assert w == assigned(data, j) and satisfies(cnf, w)
            assert w >> 28 == direct(data, j) == y[j]
            counts['direct'] += 1
        if sum(y) == 1:
            counts['balanced'] += 1
            n = sum(x == z for x, z in preds)
            hist[n] += 1
            if n == len(preds):
                good.append(data)
    print('programs, verified calls, balanced, histogram', len(blocks)**2,
          dict(counts), sorted(hist.items()))
    assert len(blocks) == 48 and counts['balanced'] == 1152
    assert hist == {0: 224, 2: 866, 4: 62}
    return good


def original(example):
    cnf = source()
    body = HashBody(29, cnf)
    blank = SimpleNamespace(**{k: getattr(body, k) for k in
                             ('mark', 'n', 'names', 'old', 'prefix', 'D',
                              'start', 'width_bits')}, source=())
    print('example', example, answers(example), readers(example),
          'source clauses, full names, active clauses', len(cnf), body.n, len(body.base))
    assert sum(x != y for x, y in zip(parameter(example, 0), parameter(example, 1))) == 2
    for sign, j in product((0, 1), repeat=2):
        rows = parameter(example, j)
        h = body.history(len(rows), 4, list(rows)+[0]*(body.q-1-len(rows)), 1 << 29, sign)
        arms = public_rows(body, None, h)
        _, tests, pins, marker = parse(blank, arms)
        recovered = tuple(sorted(read_source(blank, arms[1])))
        assert recovered == cnf and marker == 1 << 29
        raw, index = read(tests)
        assert raw == example and index == j
        # Solve only from the received triple list and its pins.
        units = [u.bit_length()-1 if u & 1 else 1-u.bit_length() for u in tests]
        w, = solutions(recovered, blank.names, units)
        actual = ((w & (marker >> 1)).bit_count() & 1) ^ pins[-1]
        assert actual == direct(raw, index) ^ sign
        for b in (0, 1):
            assert physical(body, pins, b, arms[b], body.complete(pins, b, [w])) == (b == actual)
        print('signed', sign, index, actual, w, tuple(pred[index] ^ sign for pred in readers(raw)))
        del arms


if __name__ == '__main__':
    hits = census()
    original(hits[len(hits)//2])
