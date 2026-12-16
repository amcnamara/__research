"""Vary only signs at middle occurrences of monotone paths.
Every full-pair count and the entire unsigned chronological list stay fixed."""

from collections import Counter
from itertools import combinations, pairwise
from random import Random

from choosing_a_pair_without_finding_a_propagation_witness import (
    affine_rows,
    parity,
    pivots,
)
from choosing_one_pair_on_a_fixed_matching_of_positive_triples import (
    avoid,
    clause,
    holds,
    matching,
    pairs,
)
from reading_a_forced_pattern_from_the_history_alone import close, edges, read

H = 648
BASES = (
    (4, 5, 6, 8, 16),
    (7, 9, 10, 11, 17),
    (12, 13, 14, 18, 20),
    (15, 19, 21, 22, 23),
)
FORMS = range(1, 32)


def bit(a, s):
    return (a & s).bit_count() & 1


def pattern(s, rng):
    return tuple(
        s if s % 4 == d else rng.choice([p for p in range(32) if p % 4 != d])
        for d in range(4)
    )


def build(s, record):
    rows = iter(matching(H))
    paths = {a: [] for a in FORMS}
    gate = {}
    for a in FORMS:
        if a.bit_count() >= 2:
            b = a & (-a)
            for t in parity((a, b, a ^ b), 0):
                for x, i in zip(t, next(rows), strict=True):
                    paths[abs(x)].append(i if x > 0 else -i)
    for d, B in enumerate(BASES):
        for a in B:
            x, y, z = next(rows)
            paths[1].append(-x if d & 1 else x)
            paths[2].append(-y if d & 2 else y)
            gate[a] = z if bit(a, record[d]) else -z
    fixed = {}
    for a, P in paths.items():
        if a in gate:
            assert len(P) % 2 == 0
            P.insert(len(P) // 2, gate[a])
        low, high, off = next(rows)
        paths[a] = [low, *P, -high]
        fixed[off] = 0
    for row in rows:
        fixed.update(dict.fromkeys(row, 1))
    first, second = paths[1][:2]
    history = []
    for i, v in fixed.items():
        d = -i if v else i
        history.extend([avoid(d, -first), avoid(d, second)])
    for P in paths.values():
        history.extend(avoid(a, -b) for a, b in pairwise(P))
    y = fixed.copy()
    marginals = {}
    for a, P in paths.items():
        L = len(P)
        for j, x in enumerate(P, 1):
            y[abs(x)] = bit(a, s) ^ int(x < 0)
            marginals[abs(x)] = (a, L + 1, j if x > 0 else L + 1 - j)
    word = tuple(y[i] for i in range(1, H + 1))
    assert holds(word, matching(H)) and holds(word, [clause(*t) for t in history])
    return history, marginals, word


def verify():
    for d, B in enumerate(BASES):
        assert len(pivots([a << 1 for a in B])) == 5
        assert not any(a < 4 for a in B)
        assert not set(B).intersection(a for C in BASES[:d] for a in C)
    rng = Random(381)
    sample = []
    original = None
    for s in range(32):
        for _ in range(4):
            T = pattern(s, rng)
            # Exact logical check, including all completions of every
            # choice of the two control bits.
            legal = [
                w
                for w in range(32)
                if all(bit(a, w) == bit(a, T[w % 4]) for a in BASES[w % 4])
            ]
            assert legal == [s]
            history, values, y = build(s, T)
            snap = (
                [p[:2] for p in history],
                Counter(x for h in history for x in clause(*h)),
                values,
            )
            if original is None:
                original = snap
            assert snap == original
            sample.append(y)
    # Verify all four patterns at every full edge by bit-parallel tests.
    keys = [i - 1 for i in values]
    observed = {i: sum(w[i] << j for j, w in enumerate(sample)) for i in keys}
    allbits = (1 << len(sample)) - 1
    expected = set()
    for i, j in combinations(sorted(keys), 2):
        if values[i + 1][0] == values[j + 1][0]:
            continue
        expected.add((i, j))
        for u, v in pairs:
            assert (observed[i] if u else observed[i] ^ allbits) & (
                observed[j] if v else observed[j] ^ allbits
            )
    completions = 1
    for a in FORMS:
        completions *= next(L for b, L, _ in values.values() if a == b)
    print(
        "all settings",
        H,
        len(history),
        len(sample),
        len(expected),
        completions,
        flush=True,
    )
    for s in (0, 1, 2, 3, 14, 25):
        history, _, word = build(s, pattern(s, rng))
        A = [clause(*h) for h in history]
        assert set(edges(H, close(H, A), 20)) == expected
        assert not pivots(affine_rows(matching(H) + A))
        log = []
        b = read(H, history, 20, log)
        i, j, a, c = b
        assert (i, j) in expected and (a, c) != (word[i], word[j])
        assert log[-1][0] == "project"
        assert log[-2][-2:] == (31, 26)
        print("vote", s, b, word[i], word[j], log[-2], flush=True)


if __name__ == "__main__":
    verify()
