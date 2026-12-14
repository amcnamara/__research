"""Count true cover fibers before and after the three-sector construction."""

from itertools import product

import numpy as np
from deterministic_common_zeros_from_irreducible_quadratics import (
    CheckPrint,
    evaluation,
)
from deterministic_common_zeros_from_irreducible_quadratics import scaled as old_scaled
from one_pair_of_signed_demand_matrices_for_every_formula_size import Support
from regular_covers_on_three_demand_sectors import PRIMES, Regular, scaled


def old_case():
    # Direct prefix placements, with the exact old zero-sum correction.
    G = evaluation(256, range(2))[-1][:, :600]
    Y = np.array(list(product(range(15), repeat=2))) @ G % 15
    assert np.all((Y[1:, 4:] == 0).any(axis=1))
    direct = np.bincount([sum(d) % 15 for d in product(range(1, 15), repeat=4)])
    result = []
    for s in (0, 6, 10, 1):
        good = (Y + s) % 15
        good = good[np.all(good[:, 4:] != 0, axis=1)]
        result.append(sum(int(direct[z]) for z in good[:, :4].sum(axis=1) % 15))
    assert result == [z * ((14**4 - 1) // 15) for z in (0, 9, 25, 33)]
    print("old direct", result)
    # The actual signed 32,600-column test. Check the two-sum inversion
    # coefficients by integer convolution through the complete prefix.
    G, _ = old_scaled()
    assert all(CheckPrint(q, G, 1, []).local[0].cut == 311 for q in PRIMES)
    hist = [1] + [0] * 14
    for _ in range(311):
        total = sum(hist)
        hist = [total - h for h in hist]
    assert hist[1:] == [(14**311 + 1) // 15] * 14 and hist[0] == hist[1] - 1
    print(
        "old scaled free coefficients",
        3**15,
        5**15,
        3**15 + 5**15 - 1,
        "times",
        hist[1].bit_length(),
        "bits",
    )


def scores(G, tags):
    # All message/offset pairs including zero controls, independently of
    # the new check writer. In CRT digits one coordinate carries both arms.
    words = np.array(list(product(range(15), repeat=len(G)))) @ G % 15
    triples = np.array(list(product(range(15), range(3), range(5))))
    minima = []
    for x, a, b in triples:
        c = np.choose(tags, (x, 10 * a, 6 * b))
        minima.append(int(np.min(((words[1:] + c) % 15 == 0).sum(axis=1))))
        assert np.all(c % 15 != 0) == bool(x and a and b)
    print("all pairs", len(words) * len(triples), "minimum", min(minima))
    assert min(minima) == 14


def check_rows(obj, w, rhs=None):
    rhs = {} if rhs is None else rhs
    for q in PRIMES:
        n = 0
        for r, y in obj.checks(q, rhs.get(q)):
            assert sum(int(w[q][j]) * a for j, a in r.items()) % q == y
            n += 1
        assert n == 99 * obj.length // 100


def reduced():
    T = evaluation(256, range(3))[-1][:, :500]
    G, tags = T[:2], T[2] % 3
    scores(G, tags)
    for h in (False, True):
        obj = Regular(G, tags, {3: [], 5: []}, 1, homogeneous=h)
        assert obj.factor == (112 if h else 196)
        seen = set()
        for x in range(1, 15):
            old = {q: [x % q] for q in PRIMES}
            for i in range(obj.factor):
                w = obj.lift(old, i)
                assert np.all((w[3] != 0) | (w[5] != 0))
                got, r = obj.read(w)
                assert r == i and all(list(got[q]) == old[q] for q in PRIMES)
                seen.add(bytes(((10 * w[3] + 6 * w[5]) % 15).astype(np.uint8)))
                if i in (0, obj.factor - 1):
                    check_rows(obj, w)
        assert len(seen) == 14 * obj.factor
        print("homogeneous", h, "distinct", len(seen))
        try:
            obj.lift({3: [0], 5: [0]}, 0)
        except ValueError as e:
            assert "old hole" in str(e)
        else:
            raise AssertionError("zero accepted")


def rank_and_support(obj):
    # Verify the local checks on their generators. Nonzero columns of G
    # are needed for the support-two control only on nonfree positions.
    for q in PRIMES:
        for i, (dec, r) in enumerate(zip(obj.local[q], obj.reserve, strict=True)):
            free = set(range(r.paired))
            if r.arm == q:
                free.add(r.extra)
            assert len(free | set(dec.piv) | set(dec.private)) == obj.B
            assert len(free) + len(dec.piv) + len(dec.private) == obj.B
            u = dec.table[:, dec.piv]
            assert np.array_equal(u @ dec.prediction % q, dec.table)
            assert set(np.flatnonzero(~(obj.G % q).any(axis=0))) <= free
            # A repeated column in the same sector alone gives weight two.
            signatures = {}
            for j in map(int, dec.private):
                v = tuple(dec.table[:, j])
                if v in signatures:
                    break
                signatures[v] = j
            else:
                raise AssertionError((q, i, "no repeated tail column"))
    print(
        "rank",
        99 * obj.length // 100,
        "paired",
        obj.paired,
        "extras",
        [r.arm for r in obj.reserve if r.arm],
    )


def asymmetric(G, tags):
    for stuck in PRIMES:
        rows = {stuck: [[1, 1]], 8 - stuck: []}
        obj = Regular(G, tags, rows, 2, homogeneous=True)
        assert obj.factor == 8 * 14**635 * stuck
        rank_and_support(obj)
        for first, second in ((1, 2), (0, 1)):
            old = {stuck: [first, -first % stuck], 8 - stuck: [second, second]}
            for i in (0, obj.factor // 2, obj.factor - 1):
                w = obj.lift(old, i)
                check_rows(obj, w)
                got, r = obj.read(w)
                assert r == i and all(list(got[q]) == old[q] for q in PRIMES)


def affine(G, tags):
    p = Support.small(3)
    f = Regular(G, tags, p.blank.left, 50, homogeneous=False)
    assert f.factor == 14 ** (50 * 319 - 3)
    for mask, x in ((251, (0, 1, 0)), (223, (1, 0, 1))):
        a = p.unamplified(mask, x, 2, x[2], fixed=x[:2])
        rhs = {q: p.input(mask).right(q, 2, x[2], fixed=x[:2]) for q in PRIMES}
        old = {q: [u % q for u in a] for q in PRIMES}
        i = f.factor - 2
        w = f.lift(old, i, rhs)
        assert np.all((w[3] != 0) | (w[5] != 0))
        ans, r = f.read(w, rhs)
        assert i == r and all(list(ans[q]) == old[q] for q in PRIMES)
        # All 47 transported rows see precisely their original constants.
        for q in PRIMES:
            stream = f.checks(q, rhs[q])
            for j in range(47):
                row, y = next(stream)
                assert sum(int(w[q][k]) * v for k, v in row.items()) % q == y == rhs[q][j]
                for t in (39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49):
                    assert (
                        sum(v for k, v in row.items() if k // f.B == t) % q == p.blank.left[q][j][t]
                    )
        print(
            "mask",
            mask,
            "positions",
            f.length,
            "factor power",
            f.paired,
            "rank bits",
            i.bit_length(),
        )


if __name__ == "__main__":
    old_case()
    reduced()
    table = scaled()
    asymmetric(*table)
    affine(*table)
