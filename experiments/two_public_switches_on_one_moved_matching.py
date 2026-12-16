"""A public four-program control for the common-size collision test.

The compact 31-name layout keeps the original signed body. Each of two
program bits advances a partner cycle on three rows. A separate transposition
and an RHS change move the selected word, preserving its verified bit.
"""

from collections import defaultdict
from itertools import product
from types import SimpleNamespace

from permuting_the_same_raw_pairs_at_the_missing_public_label import (
    HashBody, budget, image, labels, matches, outputs, public_rows, read_source,
    verify,
)
from reading_a_forced_mask_by_searching_the_public_hash_bucket import parse


def formula():
    rows = set()

    def add(*row):
        assert len(set(map(abs, row))) == len(row)
        if len(row) < 3:
            spare = next(i for i in range(1, 4) if i not in map(abs, row))
            add(*row, spare)
            add(*row, -spare)
        else:
            rows.add(tuple(sorted(row, key=abs)))

    def gate(y, a, b, op):
        for u, v in product(range(2), repeat=2):
            add(-a if u else a, -b if v else b, y if op(u, v) else -y)

    def copy(c, y, a):
        add(-c, -y, a)
        add(-c, y, -a)

    # D = 1..9, Z = 10..18. Ignore the first program coordinate i = D[0].
    # Store Y[2] separately on wire 19, marker on 20 and mode on Z[4].
    c, mark, r = 14, 20, 23
    add(-10)
    add(-11)
    gate(19, 3, 12, int.__xor__)
    gate(24, 2, 19, int.__or__)
    copy(c, 12, mark)
    copy(-c, 12, -24)
    copy(c, 2, 19)
    # In candidate mode Y[1] = Y[2] = i AND r. Otherwise no restriction.
    add(-r, -1, 2)
    add(-c, -2, 1)
    add(-c, -2, r)

    # Candidate Z triples are (0,1,1-r). D is Z rotated by the stored bit.
    # Regular triples have Z = 000 and arbitrary D.
    for a, u in ((4, 21), (7, 22)):
        z = a+9
        add(-z)
        if z+1 != c:
            add(-c, z+1)
            add(c, -(z+1))
        gate(z+2, c, -r, int.__and__)
        gate(u, c, a, int.__and__)
        add(-c, u, a+1)
        copy(u, a+1, z+2)
        add(-c, -(a+2), z+2)
        add(-(z+2), u, a+2)
        add(-u, -(a+2))
    gate(r, 21, 22, int.__xor__)
    gate(25, 2, 5, int.__or__)
    gate(26, 25, 8, int.__or__)
    copy(c, mark, r)
    copy(-c, mark, 26)

    # Exclude the ordinary zero label, while retaining unique gate values.
    current = 24
    for j, other in enumerate((26, 1, 4, 6, 7), 27):
        gate(j, current, other, int.__or__)
        current = j
    add(c, current, 9)
    return sorted(rows)


def solutions(rows, names, units=()):
    """Independent complete enumeration of the stated clauses, no chart."""
    todo = [tuple((i,) for i in units) + tuple(rows)]
    stack = [{}]
    while stack:
        branch, known = todo.pop(), stack.pop()
        while branch:
            first = min(branch, key=len)
            if not first:
                break
            key = abs(first[0])
            if len(first) > 1:
                todo.append(((-key,),) + branch)
                stack.append(known.copy())
                lit = key
            else:
                lit, = first
            known[key] = lit > 0
            branch = tuple(tuple(v for v in row if v != -lit)
                           for row in branch if lit not in row)
        else:
            free = set(range(1, names+1)).difference(known)
            for choice in product((0, 1), repeat=len(free)):
                merged = known | dict(zip(free, choice))
                yield sum(v << (i-1) for i, v in merged.items())


def matching(a, moved):
    slots = list(range(9))
    if moved:
        slots[1], slots[2] = 2, 1
    for i in range(2):
        if a >> i & 1:
            j = 3+3*i
            slots[j:j+3] = (j+1, j+2, j)
    return tuple((1 << j) | (1 << (9+k)) for j, k in enumerate(slots))


def pair_rows(equations):
    for row in equations:
        i, j = [k for k in range(1, 32) if row >> k & 1]
        yield i, -j if not row & 1 else j
        yield -i, j if not row & 1 else -j


def catalogue():
    words = tuple(solutions(formula(), 31))
    assert len(set(words)) == len(words) == 519
    ordinary = {}
    charts = {}
    for a in range(4):
        old, new = matching(a, False), matching(a, True)
        budget(old, new, 1)
        labels_by_word = defaultdict(list)
        for word in words:
            y = outputs(old, word)
            labels_by_word[y].append(word)
            if y:
                assert (word >> 19) & 1 == bool(y & 0b010010010)
            if not word >> 13 & 1:
                assert ordinary.setdefault(y, word) == word
        assert set(ordinary) == set(range(1, 512))
        assert all(1 <= len(labels_by_word[y]) <= 2 for y in range(1, 512))
        assert len(labels_by_word[0]) == 1
        for moved, base in enumerate((old, new)):
            equations = tuple(2*row+int(moved and not i) for i, row in enumerate(base))
            word, = [x for x in words if matches(equations, x)]
            assert word >> 13 & 1 and (word & 1) == moved
            assert (word >> 19) & 1 == a.bit_count() % 2
            assert list(solutions(formula()+list(pair_rows(equations)), 31)) == [word]
            charts[a, moved] = equations, word
            if moved:
                assert set(labels(9, image(old, equations))) == {1, 7}
        assert charts[a, 0][1] != charts[a, 1][1]
    return charts


def physical():
    charts = catalogue()
    cnf = formula()
    body = HashBody(31, cnf)
    layout = SimpleNamespace(**{k: getattr(body, k) for k in
                              ('mark', 'n', 'names', 'old', 'prefix', 'D',
                               'start', 'width_bits')}, source=())
    results = {}
    for a, moved, sign in product(range(4), range(2), range(2)):
        eqs, expected = charts[a, moved]
        h = body.history(9, 4, list(eqs)+[0]*(body.q-10), 1 << 20, sign)
        arms = public_rows(body, None, h)
        # The direct solver receives both trials and the layout, no program,
        # witness, target bit, auxiliary wire roles or private truth table.
        _, rows, pins, unit = parse(layout, arms)
        source = sorted(read_source(layout, arms[1]))
        assert source == cnf and rows == eqs and pins == h and unit == 1 << 20
        word, = solutions(source+list(pair_rows(rows)), 31)
        reply = pins[-1] ^ ((word & (unit >> 1)).bit_count() & 1)
        assert word == expected and reply == (a.bit_count() % 2) ^ sign
        for b, trial in enumerate(arms):
            assert verify(body, pins, b, trial, body.complete(pins, b, [word])) == (b == reply)
        results[a, moved, sign] = reply
        del arms
    print('names', body.names, 'source rows', len(cnf), 'trial names', body.n,
          'active clauses', len(body.base), 'count', 519, 'width', 9)
    print('rank-1 move, direct signed solves', len(results),
          'physical trials', 2*len(results), 'replies', list(results.values()))


if __name__ == '__main__':
    physical()
