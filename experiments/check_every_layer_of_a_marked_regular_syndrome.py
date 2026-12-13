"""Received checks only, plus a false early layer that passes dense decoding."""

from collections import Counter
from random import Random

from check_inner_product_in_one_marked_regular_prism_coordinate import (
    cube, ip, small_layout,
)
from decode_a_received_marked_regular_syndrome import MiniDecoder, read_bit, syndrome


def matrix_test():
    d = MiniDecoder(2)
    checked = found = 0
    for x in range(4):
        # V_x has one free bit in dimension two. The diagonal equations
        # force a=b=0 at x=00. At 01, 10 or 11 the nonzero member is
        # the corresponding slice of the sole nonzero tensor.
        other = d.slice(d.kernel_basis[0], x)
        if not x:
            other = d.space[1] ^ d.space[2]
        assert other.bit_count() == 6
        for w in range(1 << 16):
            expected = 0 if w.bit_count() <= 2 else other if (w ^ other).bit_count() <= 2 else None
            result = d.matrix(x, w)
            assert result == expected
            checked += 1
            found += result is not None
        d.matrix.cache_clear()
    print("All small slice inputs and accepted decodings", checked, found, dict(d.calls))


def cubic_test():
    rng = Random(500)
    d = MiniDecoder(4)
    u, v = d.kernel_basis[:2]
    fake = [i for i in range(16) if d.slice(v, i)]

    def noise(start, length, weight):
        return sum(1 << j for j in rng.sample(range(start, start+length), weight))

    damaged = u ^ (v & sum(d.block << (d.sz*j) for j in fake[:5]))
    damaged ^= noise(d.sz*fake[5], d.sz, 64)
    inputs = [damaged] + [u ^ noise(0, 4096, 544) for _ in range(6)]
    for word in inputs:
        assert (word ^ u).bit_count() == 544
        assert d.tensor(word) == u
    reports = Counter()
    for i in range(16):
        y = d.matrix(i, d.slice(damaged, i))
        reports["erased" if y is None else "right" if y == d.slice(u, i) else "wrong"] += 1
    assert reports == {"erased": 1, "right": 10, "wrong": 5}
    print("Larger tensors at radius 544, planted reports", len(inputs), dict(reports), dict(d.calls))


def received_test():
    m, kernel = small_layout()
    p = m.marker
    rng = Random(192916)
    d = MiniDecoder(2)
    seen = Counter()

    def run(label, e, want, verbose=False):
        rhs = syndrome(m, e)
        log = {}
        got = read_bit(m, rhs, d, log)
        assert got == want, (label, want, got, log)
        if got is not None:
            assert sum(e) <= m.t and got == e[p]
        seen[got] += 1
        if verbose:
            print(label, "initial weight, answer, recovery", sum(e), got, log)
        return log

    for a in range(4):
        run("cube", m.lift(cube(2, a)), ip(2, a))
    # For the first floor((t-1)/18) layers the short record agrees with
    # the marked dense word. Full minimization must reject that alternative.
    planted = m.lift(kernel)
    stop = (m.t-1)//kernel.bit_count()
    for bit in (0, 1):
        bad = bytearray(m.size)
        for i in range(len(m.triples)):
            start = m.fixed+3*m.k*i
            bad[start:start+3*stop] = planted[start:start+3*stop]
        bad[p] = bit
        for offset in (0, 1):
            e = bad.copy()
            used = sum(e)
            for j in range(m.t+offset-used):
                e[m.fixed+3*stop+3*j] = 1
            assert sum(e) == m.t+offset
            log = run("early trap", e, None if offset else bit, True)
            assert log["attempts"][0][0] == stop
            assert log["attempts"][0][1] == 1-bit
            assert log["attempts"][0][2] > m.t
            assert log["attempts"][1][2] == m.t+offset
    for bit in (0, 1):
        # Reachable errors at arbitrary core, tap, chain and padding names.
        e = bytearray(m.size)
        e[p] = bit
        for j in rng.sample(range(m.size-1), m.t-bit):
            e[j+(j >= p)] = 1
        assert sum(e) == m.t
        log = run("scattered", e, bit, True)
        assert log["erasures"] and log["distinct"] > 1000
    print("Final N, t, results, local recovery", m.size, m.t, dict(seen), dict(d.calls))


if __name__ == "__main__":
    matrix_test()
    cubic_test()
    received_test()
