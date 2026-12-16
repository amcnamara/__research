"""Two full prefixes at a time. The answer is forced on every pair.

One request row can be shared across headers, or a public algorithm
may specialize it to the header and keep only the correct outcome.
"""
from collections import Counter
from itertools import product
from types import SimpleNamespace

from all_masks_after_one_parallel_sat_list import basis, parity
from testing_public_index_bits_in_signed_pruning import (
    HashBody, parse, public_rows, read_source, solutions, verify,
)


def formula():
    # Old names 1,2 hold the header, 3,4 the argument, 7 the marker.
    clauses = []

    def gate(a, b, y, rule):
        for u, v in product((0, 1), repeat=2):
            clauses.append((-a if u else a, -b if v else b, y if rule(u, v) else -y))

    gate(1, 3, 5, int.__eq__)
    gate(2, 4, 6, int.__eq__)
    gate(5, 6, 7, int.__and__)
    for j in range(4):
        gate(3, 4, 8+j, lambda u, v: u+2*v == j)
    return tuple(sorted(clauses))


def test():
    cnf = formula()
    body = HashBody(11, cnf)
    layout = SimpleNamespace(**{k: getattr(body, k) for k in
                             ('mark', 'n', 'names', 'old', 'prefix', 'D',
                              'start', 'width_bits')}, source=())
    assert set(solutions(cnf, 11)) and len(set(solutions(cnf, 11))) == 16
    counts = Counter()
    for private in (False, True):
        # In the second case the public calculation pins only the
        # marker. Its negative trials leave multiple private arguments.
        matrices = []
        examples = {}
        for i, j in product(range(4), repeat=2):
            last = (1 << 7 | int(i == j)) if private else (1 << (8+j) | 1)
            equations = (2 | (i & 1), 4 | (i >> 1), last)
            examples[i, j] = last
            words = None
            for sign in (0, 1):
                data = body.history(3, 4, list(equations)+[0]*(body.q-4), 1 << 7, sign)
                arms = public_rows(body, None, data)
                _, rows, pins, mask = parse(layout, arms)
                src = tuple(sorted(read_source(layout, arms[1])))
                assert src == cnf and rows == equations and mask == 1 << 7 and pins == data
                indicator = (rows[0] & 1)+2*(rows[1] & 1)
                if private:
                    public = rows[-1] & 1
                else:
                    public = int(indicator == (rows[-1].bit_length()-9))
                assert public == (i == j)
                actual = {w for w in solutions(src, body.names)
                          if all(not parity(e & (1+2*w)) for e in rows)}
                assert len(actual) == (3 if private and i != j else 1)
                for w in actual:
                    assert parity(2*w & mask) == public
                    if not private:
                        assert (w >> 2) & 3 == j
                    elif ((w >> 2) & 3) != j:
                        counts['changed private arguments'] += 1
                    for bit in (0, 1):
                        yes = verify(body, pins, bit, arms[bit], body.complete(pins, bit, [w]))
                        assert yes == (bit == (public ^ pins[-1]))
                        counts['full', private] += 1
                if words is not None:
                    assert words == actual
                words = actual
            if i == j:
                w, = words
                matrices.append(w)
        # For fixed i evaluate its selected positive extension on all
        # requests j. Specializing to each header moves the rank into
        # the joint coefficient matrix of the last row.
        hit = [sum((1 ^ parity((2*w+1) & examples[i, j])) << j
                   for j in range(4)) for i, w in enumerate(matrices)]
        assert hit == [1, 2, 4, 8]
        rhs = [sum((examples[i,j] & 1) << j for j in range(4)) for i in range(4)]
        assert len(basis(rhs)) == (4 if private else 1)
        print('specialized, acceptance rank, RHS rank', private, len(basis(hit)), len(basis(rhs)))
    print(body.n, len(body.base), counts)
    assert counts == {('full', False): 64, ('full', True): 160, 'changed private arguments': 48}


def segmented(n, sent, guessed, k):
    # The only jointly determined control is the sent prefix. The
    # guess is the menu index. A reader can still complement per header.
    tail = n-sent-guessed
    width = (tail+k-1)//k
    side = 1 << width
    raw = lambda v: v & ((1 << tail)-1)
    def at(v, i):
        return (v >> (width*i)) & (side-1)
    def reply(i, j, guess):
        prefix = ((i >> (n-sent)) << guessed) + guess
        accept = (j >> tail) == prefix
        surviving = []
        for w in range(1 << tail):
            # A private word stores an activation flag and one-hot
            # digits. Use the common flag in the first block.
            for flag in (0, 1):
                if not flag:
                    if not accept:
                        surviving.append(0)
                elif accept and all(at(w, b) == at(j & ((1 << tail)-1), b)
                                    for b in range(k)):
                    surviving.append(int(raw(i) == w))
        assert len(set(surviving)) == 1
        return parity(i) ^ surviving[0]
    sets = []
    for guess in range(1 << guessed):
        good = set()
        for i in range(1 << n):
            truth = reply(i, i, guess)
            if all(reply(i, j, guess) != truth for j in range(1 << n) if j != i):
                good.add(i)
        assert good == {i for i in range(1 << n)
                        if (i >> tail) & ((1 << guessed)-1) == guess}
        sets.append(good)
    assert set.union(*sets) == set(range(1 << n))
    print('n, sent, guessed, banks, good counts', n, sent, guessed, k, list(map(len, sets)))


if __name__ == '__main__':
    for args in ((4, 0, 0, 2), (5, 1, 1, 2), (6, 2, 2, 1), (5, 0, 3, 2)):
        segmented(*args)
    test()
