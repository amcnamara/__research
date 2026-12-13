"""Two tiny mixed bases and several ways the sign test must decline."""
from itertools import product
from random import Random

from shared_integer_from_numbered_cubic_tables import Space, totals
from signed_directions_in_several_numbered_field_rows import propagate, verify

CELLS = [(0, 0)]*2+[(0, 1)]*4+[(1, 0)]*3+[(1, 1)]*4


def crossed(offset, seed, move=False):
    rng = Random(seed)
    names = list(range(13))
    rng.shuffle(names)
    sig = [rng.choice((-1, 1)) for _ in names]
    out = {}
    for side, q in enumerate((3, 5)):
        while True:
            a, b, c, d = (rng.randrange(q) for _ in range(4))
            if (a*d-b*c) % q:
                break
        p = Space(q)
        out[q] = []
        for weights in ((a, b), (c, d)):
            row = {(): offset*weights[1]}
            for i, (name, polarity) in enumerate(zip(names, sig)):
                if move and i == 12 and q == 5:
                    name, polarity = 13, 1
                w = weights[CELLS[i][side]]
                row[name,] = w*polarity
                row[()] += w*(polarity < 0)
            out[q].append(row)
            p.add(row)
        assert p.signed(names) is None
    ids = tuple(range(13+move))
    log = {}
    found = propagate(out, ids, log)
    if move:
        assert found is None and log['reason'] == 'zero column'
        return
    sign = tuple(sig[names.index(i)] for i in ids)
    expected = tuple(z*sign[0] for z in sign)
    for q in out:
        assert found[q][0] == expected
        assert found[q][1] == ((-offset if sign[0] == 1 else 13+offset) % q)
    assert bool(totals(13, found)) == (offset != 1)
    assert verify(out, ids, expected) == found
    assert verify(out, ids, (-expected[0],)+expected[1:]) is None


def tiny_counts(offset):
    n3 = n5 = both = broken = 0
    for vec in product((0, 1), repeat=13):
        a = sum(vec[:6]) % 3 == (sum(vec[6:])+offset) % 3 == 0
        c = sum(vec[:2])+sum(vec[6:9])
        d = sum(vec)-c+offset
        b = c % 5 == d % 5 == 0
        n3 += a
        n5 += b
        both += a and b
        broken += sum(a and c % 5 == (d-vec[-1]+extra) % 5 == 0 for extra in range(2))
    print(offset, n3, n5, both, broken)
    assert (n3, n5, both, broken) == (
        (924, 140, 0, 24) if offset == 1 else (946, 114, 1, 18))


def controls():
    ids = tuple(range(3))
    # Both fields force equality on enough pairs to connect the graph.
    # The last column in the mod-5 row has a factor two. Column
    # propagation passes through the mod-3 edge, row verification fails.
    a = {(0,): 1, (1,): 1, (2,): 1}
    b = {(0,): 1, (1,): 1, (2,): 2}
    log = {}
    assert propagate({3: [a], 5: [b]}, ids, log) is None
    assert log['reason'] == 'not in the row space'
    b[2,] = -1
    assert propagate({3: [a], 5: [b]}, ids, log) is None
    assert log['reason'] == 'inconsistent cycle'
    p = {q: [{(0,): 1, (1,): 1}, {(2,): 1}] for q in (3, 5)}
    assert propagate(p, ids, log) is None
    assert log['reason'] == 'disconnected'
    assert verify(p, ids, (1, 1, 1)) and verify(p, ids, (1, 1, -1))


if __name__ == '__main__':
    for total in range(3):
        tiny_counts(total)
        for j, moved in product(range(256), (0, 1)):
            crossed(total, j, moved)
    controls()
    print('1536 mixed bases and switches, three refusal controls')
