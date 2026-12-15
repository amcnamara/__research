"""Exact conditional checks for the locally corrected parity proposal."""

from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import product
from random import Random

from adding_a_local_correction_to_a_public_parity import (
    Cut,
    Lines,
    decoder,
    pair_of_tags,
    parity,
    rank,
    read_cut,
)
from check_rank_timing_on_two_signed_products import formula
from naming_a_multiparty_dnf_term_in_public_clause_activations import public_rows
from one_activation_body_for_all_hashes_and_parity_masks import HashBody
from recovering_a_witness_from_an_unsigned_public_duration import answer, ok


def spectra():
    """One exposed row with four tag bits and two residual rows.

    Independently compute the sign for each possible completion. Optimize
    the remaining function on a coset by direct enumeration AND characters.
    """
    checks = completions = 0
    hist = Counter()
    for exposed in range(1, 16):
        directions = [d for d in range(1, 16) if not parity(exposed & d)]
        groups = {d: [] for d in directions}
        for x, y in product(range(16), repeat=2):
            if rank([exposed, x, y]) == 3:
                (d,) = [
                    d for d in directions if not parity(x & d) and not parity(y & d)
                ]
                groups[d].append((x, y))
                completions += 1
        assert all(len(g) == 24 for g in groups.values())
        weights = []
        for p, q in product(range(16), repeat=2):
            signs = []
            classes = 0
            for d, g in groups.items():
                w = sum(1 - 2 * parity(d & ((p & x) ^ (q & y))) for x, y in g)
                keep = p & d in (0, d) and q & d in (0, d)
                assert (w == 24) == keep
                if not keep:
                    assert abs(w) <= 8
                signs.append(w)
            for a, b in product(range(2), repeat=2):
                mask = sum(
                    1 << i for i in range(4) if (p >> i & 1, q >> i & 1) == (a, b)
                )
                if mask:
                    classes += 1
            best = min(
                sum(
                    w * (1 - 2 * parity(l & d))
                    for d, w in zip(directions, signs, strict=True)
                )
                for l in range(16)
            )
            assert best >= -24 * classes - 8 * 7
            hist[best] += 1
            weights.append((signs, best))
        for b in range(2):
            coset = [y for y in range(16) if parity(exposed & y) == b]
            lookup = [[coset.index(y ^ d) for y in coset] for d in directions]
            spectra = set()
            for bits in range(256):
                vec = [1 - 2 * (bits >> i & 1) for i in range(8)]
                spectra.add(
                    tuple(sum(vec[i] * vec[r[i]] for i in range(8)) for r in lookup)
                )
            for w, optimum in weights:
                got = min(
                    sum(x * z for x, z in zip(v, w, strict=True)) for v in spectra
                )
                assert got == 8 * optimum
                checks += 256
    print(
        "completions",
        completions,
        "coset tables",
        checks,
        "exact numerators over 168",
        sorted(hist.items()),
    )


def generator():
    """Proper clauses, true paired signs and all dummy substitutions."""
    rng = Random(698712)
    checked = tests = pairs = 0
    hist = Counter()
    for m in (3, 4):
        k = m - 1
        total = 0
        for trial in range(6):
            r = [rng.randrange(16) for _ in range(m)]
            table = [[rng.getrandbits(m) for _ in range(5)] for _ in range(k - 1)]
            p = Lines(3, formula([3]), r, table)
            assert p.launch[p.zpins[0] - 1] == 0
            z = p.challenge(3)
            assert not any(
                ok(p.clauses, p.extend(x, y))
                for x in range(8)
                if x != 3
                for y in range(1 << k)
            )
            for target in range(1 << m):
                rr = [row ^ ((target ^ z) >> i & 1) for i, row in enumerate(r)]
                f = Lines(3, formula([3]), rr, table)
                block = f.outputs(target)
                tags = pair_of_tags(k, block)
                columns = [f.extend(3, y) for y in range(1 << k)]
                true = tuple(y for y, u in enumerate(columns) if ok(f.clauses, u))
                assert bool(tags) == (len(true) == 2)
                for i, row in enumerate(f.coefficients):
                    assert all(
                        sum(((u >> (j - 1)) & 1) << a for a, j in enumerate(row))
                        == block[i]
                        for u in columns
                    )
                hist[m, len(true)] += 1
                checked += len(columns)
                if not tags:
                    continue
                assert true == tags
                u, v = (columns[y] for y in tags)
                total += 1
                # Any chosen primary, prefix, generator and mixed name may
                # interact. Untouched common positions are never supplied.
                for i in range(f.size):
                    idx = tuple(
                        sorted(
                            {
                                i,
                                rng.randrange(3),
                                rng.choice(list(f.launch)),
                                f.size - 1,
                                rng.randrange(3, 3 + k),
                            }
                        )
                    )
                    t = Cut(
                        rng.getrandbits(f.size), idx, rng.getrandbits(1 << len(idx))
                    )
                    S = f.observed(t)
                    assert all(not ((u ^ v) >> j & 1) for j in S)
                    guess = sum((u >> j & 1) << g for g, j in enumerate(S))
                    assert (1 - 2 * (t(u) ^ t(v))) == f.signed(target, t, S, guess)
                    tests += 1
        print(
            "field", m, "largest proper layout", f.size, len(f.clauses), "pairs", total
        )
        pairs += total
    print(
        "targets",
        sorted(hist.items()),
        "tags",
        checked,
        "pairs",
        pairs,
        "mixed evaluations",
        tests,
    )


@lru_cache(None)
def local(size, clauses):
    """Pruner only for the short generated inputs. First three bits
    are settled by the supplied clauses. Test four tags, then fill gates
    by their truth tables in the declared order. No solution parameter.
    """
    part = [[] for _ in range(size + 1)]
    for row in clauses:
        part[max(map(abs, row))].append(row)
    payload = [x for x in range(8) if ok(part[3], x)]
    fallback = Cut(0, (0,), 0)
    if len(payload) != 1:
        return fallback
    (x,) = payload
    valid = []
    for tag in range(4):
        w = x | (tag << 3)
        for j in range(6, size + 1):
            values = [
                w | (b << (j - 1)) for b in range(2) if ok(part[j], w | (b << (j - 1)))
            ]
            if len(values) != 1:
                break
            (w,) = values
        else:
            assert ok(clauses, w)
            valid.append(tag)
    if len(valid) != 2:
        return fallback
    i = 3 if (valid[0] ^ valid[1]) & 1 else 4
    return Cut(0 if (x & 1) else 1 << i, (0, i), 8)


def read_again():
    rng = Random(44117)
    for size in range(3, 10):
        for _ in range(16):
            J = tuple(sorted(rng.sample(range(size), 3)))
            t = Cut(rng.getrandbits(size), J, rng.getrandbits(8))
            copy = read_cut(t, size, 3)
            assert all(t(x) == copy(x) for x in range(1 << size))
    print("implicit cut checks", 16 * sum(1 << i for i in range(3, 10)))


def live():
    rng = Random(73814)
    f = formula([5])
    table = [(0, 1)]  # the identity function on three field bits
    pulse = []
    for r in range(16):
        b = Lines(3, f, [r, 0, 0], table)
        t = local(b.size, b.clauses)
        assert b.observed(t) == (0,)
        v, w = (b.signed(z, t, (0,), 1) for z in (0, 1))
        if parity(r & 11):
            assert (v, w) == (0, -1)
            assert b.signed(1, t, (0,), 0) == 1
        else:
            assert (v, w) == (0, 1)
        pulse.append(Fraction(v - w, 2))
    spec = [
        sum(p * (1 - 2 * parity(i & j)) for i, p in enumerate(pulse)) / 16
        for j in range(16)
    ]
    assert spec == [Fraction(-1, 2) if j == 11 else 0 for j in range(16)]
    print("three-bit challenge", b.size, len(b.clauses), "mode", 11, spec[11])

    # Actual supplied signed trials. Try BOTH unknown raw values for
    # the selected primary bit. A false guess cannot bypass verification.
    p = HashBody(3, formula([0, 5]))

    def run(size, clauses):
        def offer(s, rows, _):
            return local(s, rows)

        outputs = set()
        for guess in range(2):
            outputs.add(
                decoder(
                    size,
                    clauses,
                    [0] * 3,
                    table,
                    0,
                    0,
                    (0,),
                    guess,
                    offer,
                    Fraction(1, 4),
                    rng,
                )
            )
        outputs.discard(None)
        return min(outputs, default=None)

    got = []
    for r, z in product([2, 3, 1, 0], range(2)):
        seed = p.history(1, 4, [r] + [0] * (p.q - 2), 2, z)
        y, x = answer(3, public_rows(p, None, seed), run, rng)
        if r in (2, 3):
            assert x == (0 if r == 2 else 5)
            assert y == z ^ (x & 1)
        else:
            assert x is None
        got.append((r, z, x, y if x is not None else None))
    print("public trials", p.n, got)


if __name__ == "__main__":
    spectra()
    read_again()
    live()
    generator()
