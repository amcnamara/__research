"""Literal rank controls with the old affine and new placement counters."""

from collections import Counter
from hashlib import sha256
from math import factorial, prod

import numpy as np
from one_common_pair_of_checks_for_all_affine_marker_queries import AffinePrint, Queries
from one_pair_of_signed_demand_matrices_for_every_formula_size import Printed, Support
from physical_fibers_above_a_signed_demand_cover import (
    LINK,
    LINK_LCM,
    SITE,
    SITE_LCM,
    Fiber,
    Suffix,
    unconditional,
)


def clauses(word, m):
    assert np.all((word[abs(m)] == (m > 0)).any(axis=1))
    assert all(
        np.count_nonzero(abs(m[:, i]) == abs(m[:, j])) == 0 for i, j in ((0, 1), (0, 2), (1, 2))
    )
    return sha256(m.tobytes()).hexdigest()


def constant(p):
    return (
        (factorial(133) // factorial(13) * SITE_LCM) ** len(p.pools)
        * prod(LINK_LCM[q] for q, _, links in p.packets if links)
        * prod(q**101 for q, _, _ in p.packets)
    )


def extra(p):
    extra_cost = {3: (32, 120), 5: (71, 274)}
    return tuple(
        len(p.pools) * z + sum(extra_cost[q][i] for q, _, links in p.packets if links)
        for i, z in enumerate((2332, 9282))
    )


def another(old, p, chart):
    """A zero local rank on every previously scored word, no site or link edits."""
    t = Suffix(old)
    for j, g in enumerate(p.pools):
        t.cutoff([p.mask[i] for i in g], SITE, 0)
        for cuts in chart.pools[j].legs:
            for cut in cuts:
                t.cutoff(cut.names, LINK[len(cut.names)], 0)
    return np.array(t.z), np.array(t.rows)


def test_local():
    for k, w, steps, expected in (
        (3, LINK[3], 6, (32, 120)),
        (5, LINK[5], 10, (71, 274)),
        (133, SITE, 25740, (2332, 9282)),
    ):
        digests = set()
        for value, weight in w.items():
            variables = [0] * 6 + [1] * value + [0] * (k - value)
            first = 6 + k
            offset = first + k * (2 * k.bit_length() - 1)
            cap = steps // weight
            for i in {0, cap - 1}:
                t = Suffix(variables)
                t.cutoff(list(range(6, first)), w, i)
                word = np.array(t.z)
                assert expected == (len(word) - first, len(t.rows))
                m = np.array(t.rows)
                digests.add(clauses(word, m))
                # Flip only the rank, then recompute all forced gate outputs
                # using their four original forbidden rows. The next index fails.
                if cap == 1 << (steps - 1).bit_length():
                    continue
                names = range(offset, offset + (steps - 1).bit_length())
                for h, j in enumerate(names):
                    word[j] = cap >> h & 1
                bad = 0
                for x, y, z in t.rows:
                    if word[abs(x)] == int(x > 0) or word[abs(y)] == int(y > 0):
                        continue
                    if z == 3:
                        bad += 1
                    else:
                        assert abs(z) > 5
                        word[abs(z)] = int(z > 0)
                assert bad == 1
                assert np.count_nonzero(~(word[abs(m)] == (m > 0)).any(axis=1)) == 1
        assert len(digests) == 1
        print("local", k, "cases", len(w), "bits and clauses", expected)


def pairs():
    p = AffinePrint(Queries({3: ((1, 2),), 5: ((1, 4),)}, {3: (0,), 5: (0,)}, 0, 2), None)
    assert Counter(q for q, _, _ in p.packets) == {3: 7, 5: 7}
    raw = [Fiber(p, 0, [i, i]) for i in range(1, 15)]
    modified = [Fiber(p, 0, [i, i], True) for i in range(1, 15)]
    assert {f.count for f in modified} == {constant(p)}
    mod = 10**9 + 7
    residue = [f.count % mod for f in raw]
    assert len(set(residue)) == 14 and residue[:2] == [140434816, 76246684]
    assert extra(p) == (5282, 20928)
    print("original residues", residue)
    print("augmented", constant(p).bit_length(), constant(p) % mod)
    # Independent count using binomial jumps between the raw packet
    # boundaries, without the backward recursion.
    from math import comb

    for i, f in enumerate(raw):
        for b in f.pools:
            ways = [1] + [0] * 133
            last = 0
            for j, cuts in enumerate(b.legs):
                if cuts or j == 133:
                    seq = []
                    for k in range(134):
                        coeff = sum(
                            ways[y] * comb(j - last, k - y)
                            for y in range(max(0, k - j + last), min(last, k) + 1)
                        )
                        for c in cuts:
                            r = (c.base + c.sign * k) % len(c.names)
                            coeff *= 2 if r == 0 else comb(len(c.names), r)
                        seq.append(coeff)
                    ways = seq
                    last = j
            assert ways[60 + i] == b.ways[0][0]

    def weight(x):
        return prod(
            c.count(sum(x[:j]), False) for j, cuts in enumerate(raw[0].pools[0].legs) for c in cuts
        )

    assert weight([1] * 60 + [0] * 73) == 96 and weight([0] * 73 + [1] * 60) == 3600
    digests = set()
    for i in (0, 1, 13):
        for f in (raw[i], modified[i]):
            for j in {0, f.count // 3, f.count - 1}:
                word, n, appendix = f.unrank(j)
                if appendix is None:
                    assert (len(word) - 1, n) == (90387, 1338338)
                    aug, rows = another(word, p, f)
                    assert np.array_equal(aug[: len(word)], word)
                    digests.add(clauses(aug, rows))
                else:
                    assert (len(word) - 1, n) == (95669, 1359266)
                    digests.add(clauses(word, appendix))
    assert len(digests) == 1
    print("18 literal words, re-extended 9, digest", next(iter(digests))[:16], flush=True)
    # No genuine count when the two totals violate even one prime.
    for ys in ([1, 4], [1, 6], [1, 2]):
        try:
            Fiber(p, 0, ys)
        except ValueError:
            continue
        raise AssertionError("accepted unequal inputs")


def fixed():
    host = Support.small(3)
    same = set()
    for i, word in ((251, (0, 1, 0)), (223, (1, 0, 1))):
        mark = word[0]
        cover = host.unamplified(i, word, 0, mark)
        for mode in ("single", "balanced"):
            p = Printed(host, i, 0, mode=mode)
            f = Fiber(p, mark, cover, True)
            assert f.count == constant(p)
            w, n, suffix = f.unrank(f.count // 3 if mark else f.count - 1)
            e = extra(p)
            base = (3062660, 40615756 if mode == "single" else 40615806)
            assert (len(w) - 1, n) == tuple(b + c for b, c in zip(base, e, strict=True))
            # The clause switches change only known header signs. On the
            # all-active word the unchanged witness loses exactly one row.
            z = Printed(host, 255, 0, mode=mode)
            assert p.packets == z.packets and p.pools == z.pools
            last, blank = unconditional(z)
            assert len(w) - 1 == last and np.array_equal(blank, suffix)
            h, h0 = np.array(z.header), np.array(p.header)
            assert np.count_nonzero(h != h0) == (1 if mode == "single" else 4)
            assert np.count_nonzero(~(w[abs(h)] == (h > 0)).any(axis=1)) == 1
            digest = clauses(w, suffix)
            same.add((mode, digest))
            print(mode, i, len(w) - 1, n, e, digest[:14], f.count.bit_length(), flush=True)
    assert len(same) == 2


if __name__ == "__main__":
    test_local()
    pairs()
    fixed()
