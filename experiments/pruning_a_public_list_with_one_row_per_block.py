"""One parity per block to select an arbitrary list of SAT prefixes.

No prefix bits, code words or lists are given separately to the readers.
The two-bank case uses three physical bits before the eight indicators.
All source solutions and both complete arms are checked from public rows.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations, product
from math import comb
from types import SimpleNamespace

from balancing_opposite_public_witness_indices import (
    Menu, budget, search, verify as certify, voters,
)
from testing_public_index_bits_in_signed_pruning import (
    HashBody, parse, public_rows, read_source, solutions, verify,
)
from all_masks_after_one_parallel_sat_list import apply, basis, parity


def predicate(allowed):
    """The binary input before adding an index and one-hot gates."""
    return tuple(tuple(-j if w >> (j-1) & 1 else j for j in (1, 2))
                 for w in range(4) if w not in allowed)


def bank(i, a, x):
    return 4 + 4*i + 2*a + x


def compile_formula(rows):
    # Bank i is indexed by a copy of bit 3 and the i-th assignment bit.
    clauses = set()
    for row in rows:
        clauses.update((*row, v) for v in (3, -3))
    for i, a, x in product(range(2), repeat=3):
        for b, c in product(range(2), repeat=2):
            v = bank(i, a, x)
            clauses.add((-(i+1) if c else i+1, -3 if b else 3,
                         v if (a, x) == (b, c) else -v))
    return tuple(sorted(clauses))


def encode(menu, j, offset):
    """Bit 0 is the constant 1 on both rows. The mask never changes."""
    assert menu.k == 1 or menu.depth == 0
    rows = []
    for i in range(2):
        row = 1
        for w, code in zip(menu.prefixes, menu.codes):
            a = code >> j & 1
            for x in range(2):
                if i >= menu.depth or x == w >> i & 1:
                    row |= 1 << bank(i, a, x)
        if offset >> i & 1:
            # These three columns have zero sum on every legal word.
            row ^= 1 << (i+1) | 1 << bank(i, 0, 1) | 1 << bank(i, 1, 1)
        rows.append(row)
    assert rows[0] & rows[1] == 1 and min(rows) > 1
    return tuple(rows)


def decode(rows):
    result = []
    pos = 0
    for i, row in enumerate(rows):
        if row >> (i+1) & 1:
            pos |= 1 << i
            row ^= 1 << (i+1) | 1 << bank(i, 0, 1) | 1 << bank(i, 1, 1)
        result.append(row)
    return pos, {(w, a) for w in range(4) for a in range(2)
                 if all(r >> bank(i, a, w >> i & 1) & 1 for i, r in enumerate(result))}


def exercise(allowed, sign):
    base = predicate(allowed)
    cnf = compile_formula(base)
    body = HashBody(11, cnf)
    blank = SimpleNamespace(**{k: getattr(body, k) for k in
                            ('mark', 'n', 'names', 'old', 'prefix', 'D',
                             'start', 'width_bits')}, source=())
    totals = Counter()
    received = {}

    @lru_cache(maxsize=None)
    def panel(menu, j, offset):
        rows = encode(menu, j, offset)
        data = body.history(2, 4, list(rows)+[0]*(body.q-3), 8, sign)
        arms = public_rows(body, None, data)
        _, equations, pins, mask = parse(blank, arms)
        source = tuple(sorted(read_source(blank, arms[1])))
        assert mask == 8 and source == cnf and equations == rows and pins == data
        # Everything read by the direct solver comes from the printed arms.
        position, pairs = decode(equations)
        assert position == offset
        assert pairs == {(x, menu.value(x) >> j & 1) for x in range(4) if menu.valid(x)}
        assert received.setdefault(pins, (position, pairs)) == (position, pairs)
        chosen = []
        for w in solutions(source, body.names):
            if all(not parity((2*w+1) & eq) for eq in equations):
                found = parity((2*w+1) & mask)
                chosen.append((w & 3, found))
                for b in (0, 1):
                    passed = verify(body, pins, b, arms[b], body.complete(pins, b, [w]))
                    assert passed == (found ^ pins[-1] == b)
                    totals['full'] += 1
        assert sorted(chosen) == sorted((w, a) for w, a in pairs if w in allowed)
        possible = {b for _, b in chosen}
        totals[('dead', 'forced', 'flexible')[len(possible)]] += 1
        return position, pins[-1], min(possible, default=0)

    def run(direct):
        def reply(menu, j, prior):
            pos, invert, solved = panel(menu, j, len(prior))
            raw = tuple(b ^ invert for b in prior)
            # Normalize the two physical polarities in the search.
            prev, other = voters(0, tuple(b ^ invert for b in raw))
            measured = (prev ^ invert, (solved if direct else other) ^ invert)
            assert pos == len(prior)
            return tuple(b ^ invert for b in measured)
        stats = Counter()
        x, paths = search(2, base, 2, 2, 3, 1, reply, stats)
        real = certify(2, base, 2, 2, 3, reply, x, paths)
        if direct:
            assert (x in allowed if allowed else x is None) and not real
        if allowed == (1,) and not direct:
            assert x is None and len(paths) == 8
            assert real == [((0, 1, 0, 1), [[1, 0], [1, 1]])]
        if not allowed:
            assert x is None and not real
        print(allowed, sign, direct, x, len(paths), real[:1])

    run(False)
    run(True)
    if len(allowed) == 4:
        panel(Menu(1, (0, 1), 1, (0, 1)), 0, 0)
        assert totals['flexible']
    print('names, clauses, unique histories, checks',
          body.n, len(body.base), len(received), dict(totals))
    return totals


def lists():
    # Three blocks of unequal length. A common private label z ensures
    # that each block restriction refers to the same candidate prefix.
    sizes = (2, 1, 1)
    cap = 4
    all_words = range(16)
    tested = 0
    leakage = 0
    for depth in range(1, 5):
        m = min(3, 1 << depth)
        for chosen in permutations(range(1 << depth), m):
            codes = (1, 0, 3)[:m]
            table = []
            start = 0
            for size in sizes:
                low = (1 << size)-1
                known = low & (((1 << depth)-1) >> start)
                table.append({(a, y) for x, a in zip(chosen, codes)
                              for y in range(low+1) if y & known == (x >> start) & known})
                start += size
            matches = set()
            for w in all_words:
                groups = (w & 3, w >> 2 & 1, w >> 3)
                active = [set(a for a in range(cap) if (a, y) in t)
                          for t, y in zip(table, groups)]
                for a in set.intersection(*active):
                    matches.add((w, a))
                leakage += int(all(active) and not set.intersection(*active))
            truth = {(w, a) for x, a in zip(chosen, codes) for w in all_words
                     if w % (1 << depth) == x}
            assert matches == truth
            tested += 1
    assert leakage > 0
    print('ordered lists, extra words without common index', tested, leakage)


def sharp():
    # Exact decision outputs are easy here. Only the common selectors
    # are being priced. Even with copies, their linearizations must
    # distinguish each chosen representative from all the others.
    for n, k in ((4, 2), (6, 3), (8, 4)):
        side = 1 << (n//k)
        names = k*side + 1
        # Block j flags the private word's j-th digit. A final flag
        # indicates the dummy, the only other allowed candidate.
        def digits(x):
            return [side*j+x//(side**j) % side for j in range(k)]
        rows = []
        for x in range(1, 1 << n):
            eqs = [1 | (2 << j) | (1 << names) for j in digits(x)]
            coeff = apply(eqs, 1, 1, names)
            rows.append(coeff)
            for w in range(1 << n):
                values = (w == 0) << (names-1)
                if w:
                    values += sum(1 << j for j in digits(w))
                assert all(not parity(eq & (1+2*values)) for eq in eqs) == (w in (0,x))
        rank = len(basis(rows))
        assert rank == len(rows) <= sum(comb(names, j) for j in range(k+1))
        print('n, k, free indicator and dummy names, selector rank', n, k, names, rank)


if __name__ == '__main__':
    assert budget(2, 2, 3) == (4, 0)
    lists()
    sharp()
    result = Counter()
    for words, polarity in product(((1,), (), tuple(range(4))), (0, 1)):
        result.update(exercise(words, polarity))
    assert result == {'full': 52, 'dead': 18, 'forced': 14, 'flexible': 4}
    print('all signed arms', result)
