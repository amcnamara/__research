"""Numbered input controls, invalid bitstrings and the finite rank rotation."""

import tempfile
from fractions import Fraction as F
from random import Random

import numpy as np
from inverse_rank_on_balanced_demand_words import (
    Code,
    acquire,
    emit,
    exchange,
    free,
    inverse,
    numbered,
    rank_path,
    read_small,
    rot_counts,
)
from one_common_pair_of_checks_for_all_affine_marker_queries import AffinePrint, Queries
from one_pair_of_signed_demand_matrices_for_every_formula_size import Printed, Support
from physical_fibers_above_a_signed_demand_cover import Fiber, paper


def bad(fn, *args):
    try:
        fn(*args)
    except ValueError:
        return
    raise AssertionError("admitted a malformed input")


def literal():
    p = AffinePrint(Queries({3: ((1, 2),), 5: ((1, 4),)}, {3: (0,), 5: (0,)}, 0, 2), None)
    rng = Random(1508)
    checks = 0
    for d in range(1, 15):
        for mark in (0, 1):
            f = Fiber(p, mark, (d, d), True)
            k = f.count
            r = 0 if d == 1 and mark == 0 else k - 1 if d == 14 and mark == 1 else rng.randrange(k)
            w, n, _ = f.unrank(r)
            assert len(w) == 95670 and n == 1359266
            c = inverse(p, w)
            assert c == Code(mark, (d, d), r)
            if d == 1 and mark == 0:
                assert np.array_equal(exchange(p, exchange(p, w)), w)
                bad_code = Code(0, (d, d), k)
                assert exchange(p, bad_code) == bad_code
                # The two XOR evaluations at the old word basis vector.
                assert not np.any(emit(p, c)[1:] ^ w[1:])
                bad(inverse, p, w[:-1])
                bad(emit, p, Code(0, (d, d), k))
                bad(emit, p, Code(0, (d, 2), 0))
                bank = p.start + sum(len(paper(q, len(s))[2]) for q, s, _ in p.packets)
                tail = bank + 120 * 264 * 2
                q, s, cut = p.packets[0]
                groups = [
                    (2,),
                    (3,),
                    (cut[0],),
                    tuple(p.start + free(q, len(s))[0]),
                    (bank + 133,),
                    (tail,),
                    (len(w) - 1,),
                    tuple(range(tail + 133 * 15, tail + 133 * 15 + 15)),
                ]
                for i, g in enumerate(groups):
                    stale = w.copy()
                    if i in (3, 7):
                        stale[list(g)] = int(i == 7)
                    else:
                        stale[list(g)] ^= 1
                    assert not np.array_equal(stale, w)
                    bad(inverse, p, stale)
                    assert exchange(p, stale) is stale
                stale = w.copy()
                stale[bank + 264 : bank + 264 * 2] = stale[bank : bank + 264]
                bad(inverse, p, stale)
            checks += 1
    print("all digits", checks, "invalid", 12, "rank bits", k.bit_length(), flush=True)
    return k


def full(mask, x, query, fixed, mode):
    h = Support.small(3)
    blank = Printed(h, 0, mode=mode, seed=11)
    msg = Printed(h, mask, query, fixed=fixed, mode=mode, seed=587 + mask)
    mark = x[query] if query is not None else 1
    ds = h.unamplified(mask, x, query, mark, fixed=fixed)
    f = Fiber(msg, mark, ds, True)
    i = Random(419 * mask).randrange(f.count)
    w, n, _ = f.unrank(i)
    with tempfile.TemporaryFile() as tmp:
        for block in numbered(msg):
            np.asarray(block, dtype=np.int32).tofile(tmp)
        tmp.flush()
        assert tmp.tell() == 12 * n
        stream = np.memmap(tmp, dtype=np.int32, mode="r+", shape=(n, 3))
        pub, params = read_small(stream)
        assert params == (mask, query, fixed)
        c = inverse(pub, w)
        assert c == Code(mark, ds, i)
        bits = tuple((d + 2) % 15 for d in c.digits[:39:13])
        assert bits == x and all(
            any((x[abs(z) - 1] == int(z > 0)) for z in row)
            for j, row in enumerate(h.clauses)
            if (mask >> j) & 1
        )
        if mode == "single":
            other = Printed(h, 255, query, fixed=fixed, mode=mode, seed=587 + mask)
            delta = np.nonzero(np.asarray(other.header) != np.asarray(pub.header))
            assert len(delta[0]) == 1
            stream[delta] *= -1
            stale, params = acquire(blank, stream)
            assert params == (255, query, fixed)
            bad(inverse, stale, w)
            stream[delta] *= -1
            # Shift one actual ordered post-header row and one suffix gate.
            for pos in (len(pub.header), n - 1):
                stream[pos, 1] *= -1
                bad(acquire, blank, stream)
                stream[pos, 1] *= -1
            bad(acquire, blank, stream[:-1])
        del stream
    print(mode, mask, query, fixed, mark, len(w) - 1, n, f.count.bit_length(), flush=True)
    return f.count


def finite_rotations(big):
    # Test A R A* R A literally for a complete list of dyadic addresses.
    worst = 0
    for n in range(1, 16):
        for a in range(n + 1):
            b = 6
            d = 1 << b
            u, v, y, z = rot_counts(a, n, b)
            addr = np.array([1] * u + [1j] * v + [1] * y + [-1] * z)

            # Hadamard on addresses, signed permutation on the two real components.
            def had(x, b=b, d=d):
                out = x.copy()
                for i in range(b):
                    t = out.reshape(-1, 2, 1 << i)
                    left, right = t[:, 0, :].copy(), t[:, 1, :].copy()
                    t[:, 0, :] = left + right
                    t[:, 1, :] = left - right
                return out / np.sqrt(d)

            def act(x, sign, addr=addr):
                return had((addr if sign == 1 else addr.conj()) * had(x))

            def reflect(x):
                x[0] *= -1
                return x

            e = np.zeros(d, dtype=complex)
            e[0] = 1
            g = -act(reflect(act(reflect(act(e, 1)), -1)), 1)
            val = (u + 1j * v) / d
            assert abs(g[0] - (3 - 4 * abs(val) ** 2) * val) < 1e-12
            worst = max(worst, np.linalg.norm(g - (np.sqrt(a / n) + 1j * np.sqrt(1 - a / n)) * e))
    print("rotation", 135, "worst", worst, flush=True)
    # Exact probability of each rank in the ideal prefix construction.
    count = 0
    for k in range(1, 121):
        for i in range(k):
            prob = F(1)
            for j, (a, n) in enumerate(rank_path(k, i)):
                prob *= F(n - a if (i >> ((k - 1).bit_length() - 1 - j)) & 1 else a, n)
            assert prob == F(1, k)
            count += 1
    assert count == 7260
    for k in big:
        w = (k - 1).bit_length()
        assert k % 3 == 0
        b = (128 * w).bit_length() + 25
        for j in (w, w // 2, w // 31, 65, 21, 8, 2, 1):
            n = (k - 1) % (1 << j) + 1
            a = min(n, 1 << (j - 1))
            u, v, _, _ = rot_counts(a, n, b)
            for num, x in ((a, u), (n - a, v)):
                assert x * x * n <= num << (2 * b - 2) < (x + 2) ** 2 * n
            norm = F(u * u + v * v, 1 << (2 * b))
            assert 1 - norm * (3 - 4 * norm) ** 2 == (1 - norm) * (1 - 4 * norm) ** 2
        print("Dyadic clock", w, b, flush=True)


if __name__ == "__main__":
    k = literal()
    large = full(251, (0, 1, 0), 0, (), "single")
    full(223, (1, 0, 1), 2, (1, 0), "balanced")
    finite_rotations((k, large))
