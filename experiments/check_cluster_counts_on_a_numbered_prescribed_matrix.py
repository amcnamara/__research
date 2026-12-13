"""Original matrix read, all orientations of small simultaneous partitions."""
from itertools import product
from random import Random
import numpy as np

from check_prescribed_cubic_moments_from_written_matrix_rows import (
    small_layout, rows_of, syndrome, cube,
)
from cluster_counts_before_a_common_signed_row import aggregate, blocks, combine, read


def random_words():
    rng = Random(2941)
    total = over = trials = 0
    for n in range(1, 10):
        ids = rng.sample(range(2000), n)
        for _ in range(8):
            samples = []
            basis = [tuple(rng.randrange(q) for q in (3, 5)) for _ in range(4)]
            for i in ids:
                v = rng.choice(basis)
                sign = rng.choice((-1, 1))
                samples.append(tuple(sign*j for j in v))
            fields = {q: [{(i,): v[k] for i, v in zip(ids, samples)} |
                          {(): rng.randrange(q)}] for k, q in enumerate((3, 5))}
            groups = blocks(fields, ids)
            equations = list(aggregate(fields, groups))
            has = False
            for x in product(range(2), repeat=n):
                values = dict(zip(ids, x))
                counts = [sum(values[i] == b for i, b in group) for group in groups]
                ok = True
                for q, c, row in equations:
                    a = sum(w*(1 if not i else values[i[0]]) for i, w in fields[q][0].items())
                    assert (a-c-sum(u*v for u, v in zip(row, counts))) % q == 0
                    ok &= a % q == 0
                total += 1
                has |= ok
                stats = {}
                restricted = {group: (w,) for group, w in zip(groups, counts)}
                assert combine(fields, ids, restricted.get, stats) == ok
            stats = {}
            returned = combine(fields, ids, lambda g: range(len(g)+1), stats)
            if stats.get('over cap'):
                assert returned
                over += 1
            else:
                assert returned == has
            trials += 1
    print('binary settings, unrestricted passages, over cap', total, trials, over)


def physical():
    m, _ = small_layout()
    rows = rows_of(m)
    answers = []
    for u, toggle in product(range(4), range(2)):
        word = np.frombuffer(m.lift(cube(2, u)), dtype=np.uint8).copy()
        word[m.marker] ^= toggle
        rhs = syndrome(rows, word)
        log = {}
        got = read(rows, rhs, m.marker, m.t, log)
        assert set(log) == {('miniature',)}
        assert got == word[m.marker]
        answers.append(got)
    assert read(rows, rhs, m.marker, m.t+1, {}) is None
    bad = rows.copy()
    bad[0, 0] = bad[0, 1]
    assert read(bad, rhs, m.marker, m.t, {}) is None
    print('physical miniature', len(rows), m.t, answers)


if __name__ == '__main__':
    random_words()
    physical()
