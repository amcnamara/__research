"""Check the same candidate-index search on two public input formats.

The seven-name direct format uses all three-input monomials. Its received
affine row and query mask encode arbitrary lookup tables. Separately check
the raw pair permutation format on the full chart of candidate ranks.
"""

from collections import Counter
from functools import lru_cache
from itertools import product
from types import SimpleNamespace

from deleting_the_least_supported_sat_prefix_index import check, satisfies
from permuting_the_same_raw_pairs_at_the_missing_public_label import (
    HashBody, budget, make, masks, matches, outputs, parity, prefix_masks,
    public_rows, read_source, verify,
)
from reading_a_forced_mask_by_searching_the_public_hash_bucket import parse
from two_public_switches_on_one_moved_matching import solutions


# First the variables, then the three pairs and the triple.
FACTORS = (1, 2, 4, 3, 5, 6, 7)


def extend(x):
    return sum(((x & a) == a) << i for i, a in enumerate(FACTORS))


def parity_function(f):
    """Möbius inversion. The low bit is the constant coefficient."""
    table = [f(x) for x in range(8)]
    for j in (1, 2, 4):
        for x in range(8):
            if x & j:
                table[x] ^= table[x ^ j]
    mask = sum(table[a] << i for i, a in enumerate((0, *FACTORS)))
    assert all(parity(mask & (1+2*extend(x))) == f(x) for x in range(8))
    return mask


def signed_body(rows):
    cnf = list(rows)
    for a, b, gate in ((1, 2, 4), (1, 3, 5), (2, 3, 6), (3, 4, 7)):
        for x, y in product(range(2), repeat=2):
            cnf.append((-a if x else a, -b if y else b, gate if x and y else -gate))
    assert all(tuple(sorted(row, key=abs)) == row for row in cnf)
    return HashBody(7, cnf)


def public_bits(count, h, initial, sign):
    """A fixed reader menu using the public index and the printed polarity."""
    for i in range(count):
        word = 2*(i % 3+1) if initial else (0, 1, 3, 4, 5)[(i//3) % 5]
        if not initial and count == 7:
            word = 2*((i//3) % 2)
        yield (word >> h & 1) ^ sign ^ (i & 1)


def printed(rows, count, sign, exact):
    body = signed_body(rows)
    layout = SimpleNamespace(**{k: getattr(body, k) for k in
                              ('mark', 'n', 'names', 'old', 'prefix', 'D',
                               'start', 'width_bits')}, source=())
    stats = Counter()
    book = {}

    @lru_cache(None)
    def ask(menu):
        words = [0]*count
        row = parity_function(lambda x: int(not menu.valid(x)))
        for h in range(menu.k):
            # Width one, enabled. The public choice of enabled setting
            # exposes initial/later round and column, independently of truth.
            initial = menu.codes[0] != 0
            status = 4+h+(0 if initial else 3)
            mask = parity_function(lambda x: (menu.value(x) >> h & 1)
                                   if menu.valid(x) else 0)
            history = body.history(1, status, [row]+[0]*(body.q-2), mask, sign)
            arms = public_rows(body, None, history)
            _, constraints, pins, received = parse(layout, arms)
            source = read_source(layout, arms[0])
            assert source == set(body.source) and tuple(constraints) == (row,)
            assert pins == history and received == mask
            w = layout.width_bits
            stage, column = divmod(sum(pins[w+j] << j for j in range(w))-4, 3)
            votes = list(public_bits(count, column, not stage, pins[-1]))
            choices = set()
            old = set()
            for x in solutions(source, 7):
                if any(parity(u & (1+2*x)) for u in constraints):
                    continue
                old.add(x)
                b = parity(received & (1+2*x)) ^ pins[-1]
                choices.add(b)
                for y, trial in enumerate(arms):
                    accepted = verify(body, pins, y, trial, body.complete(pins, y, [x]))
                    assert accepted == (y == b)
                    stats['physical'] += 1
            # Independent reference, never an input to the weak voters.
            assert old == {extend(x) for x in range(8) if menu.valid(x) and satisfies(rows, x)}
            assert choices == {(menu.value(x & 7) >> h & 1) ^ sign for x in old}
            if exact:
                votes[-1] = min(choices, default=1)
            stats[('dead', 'forced', 'flexible')[len(choices)]] += 1
            book[menu, h] = frozenset(choices)
            for i, bit in enumerate(votes):
                words[i] |= bit << h
        return tuple(words)

    runs, witness, path = check(3, rows, count, 3, ask, sign)
    print('printed', count, sign, exact, len(body.base), body.n, witness, dict(stats),
          dict(runs), 'cuts', [(m.k, j) for m, j in path])
    return book, witness


def raw(rows, book):
    """Use a public table of at most sixteen scheduled index programs.

    Only keys (the menus and column numbers) enter the program. Construct
    them again with both signs below. The extension check reads all rows.
    """
    keys = tuple(book)
    assert len(keys) <= 16
    d = 5  # result, three variables, even check bit

    def accepts(u, w):
        if parity(w):
            return False
        key = sum(((u >> (1+2*i)) & 1) << i for i in range(4))
        if key >= len(keys):
            return False
        menu, h = keys[key]
        x = (w >> 1) & 7
        return (menu.valid(x) and satisfies(rows, x)
                and (w & 1) == (menu.value(x) >> h & 1))

    chart = make(9, d, accepts)
    width, m = d+1, chart.m
    slot = tuple((1 << i) | (1 << (m+i)) for i in range(m))
    count = Counter()
    for index, key in enumerate(keys):
        A = list(slot)
        for j in range(4):
            if index >> j & 1:
                row = 1+2*j
                for k in range(width):
                    a, b = row*width+k, (row+1)*width+k
                    A[a], A[b] = (1 << a) | (1 << (m+b)), (1 << b) | (1 << (m+a))
        B = masks(A, True, 1, d, m)
        budget(A, B, d-1)
        moved = tuple(2*a+int(i == 0) for i, a in enumerate(B))
        left, right = {}, {}
        for rank in range(chart.region, chart.spare):
            y, payload, b = chart.unprogrammed(rank)
            w = payload >> 1
            z = 2*prefix_masks(w, d)
            for i in (2, 4, 6, 8):
                z |= payload << (i*width)
            wire = (y ^ z) | (z << m)
            if not outputs(A, wire):
                assert w not in left
                left[w] = rank, b
            if matches(moved, wire):
                assert w not in right
                right[w] = rank, b
            count['candidate ranks'] += 1
        # An independent extension census on the original three variables.
        menu, h = key
        wanted = set()
        for x in range(8):
            if menu.valid(x) and satisfies(rows, x):
                value = 2*x + (menu.value(x) >> h & 1)
                wanted.add(value + (parity(value) << (d-1)))
        assert set(left) == set(right) == wanted
        for w, (rank, b) in left.items():
            assert right[w] == (rank + (1 << d), b)
        assert {b for _, b in left.values()} == book[key]
        count['lifts per matching'] += len(left)
        count[('dead', 'forced', 'flexible')[len(book[key])]] += 1
    print('typed m, d, index columns', m, d, len(keys), dict(count))


def main():
    for count, good in ((16, (2,)), (7, (2, 6)), (16, ())):
        rows = [tuple(-i if x >> (i-1) & 1 else i for i in range(1, 4))
                for x in range(8) if x not in good]
        positive = None
        for sign, exact in product(range(2), (False, True)):
            book, x = printed(rows, count, sign, exact)
            assert (x in good if exact and good else x is None)
            if exact:
                continue
            if not sign:
                positive = book
                if count == 16:
                    raw(rows, book)
            else:
                assert positive.keys() == book.keys()
                assert all(positive[k] == {1-b for b in vv} for k, vv in book.items())


if __name__ == '__main__':
    main()
