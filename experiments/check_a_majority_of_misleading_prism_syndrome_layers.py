"""Independently price both marked signs from the written regular checks."""
from itertools import chain
import numpy as np

from check_inner_product_in_one_marked_regular_prism_coordinate import small_layout
from decode_a_received_marked_regular_syndrome import MiniDecoder, read_bit


def rows_of(m):
    rows = np.fromiter(chain.from_iterable(m.rows()), dtype=np.int32).reshape(-1, 3)
    assert rows.shape == (m.size, 3)
    assert np.all(np.bincount(rows.ravel(), minlength=m.size) == 3)
    assert np.all(np.diff(np.sort(rows, axis=1), axis=1) > 0)
    return rows


def syndrome(rows, word):
    a, b, c = rows.T
    return bytearray(word[a] ^ word[b] ^ word[c])


def check_kernel(m, rows):
    # Identify forced equalities from the printed socket rows. All numbers
    # below refer to the unreordered, zero-based native matrix.
    size, rep, chains = m.c.unpadded * 2, m.k, len(m.triples)
    num = m.size-m.finish
    assert num % 3 == 0
    assert np.array_equal(rows[m.finish:],
                          m.finish + (np.arange(num)[:, None]+np.arange(3)) % num)
    a = m.finish-(3*rep-2)*chains
    b = a-4*m.groups
    assert size+5*m.groups == m.fixed
    blocks = rows[b:a].reshape(m.groups, 4, 3)
    taps = np.arange(size, m.fixed, 5)
    # First three checks impose equal bits on the three taps. The fourth
    # forces their common value to zero and the last pair is free and equal.
    assert np.all(blocks == taps[:, None, None]+np.array(
        [[0, 3, 4], [1, 3, 4], [2, 3, 4], [0, 1, 2]]))
    tail = rows[a:m.finish].reshape(chains, 3*rep-2, 3)
    first = m.fixed+3*rep*np.arange(chains)
    core = first[:, None, None] + 3*np.arange(rep)[None, :, None] + np.arange(3)
    assert np.array_equal(tail[:, ::3], core)
    for j in range(2):
        # The difference with the row at this level enforces equality
        # across levels at j. The third follows by the local parity.
        mask = np.zeros(3, dtype=int)
        mask[j] = 3
        assert np.array_equal(tail[:, j+1::3], core[:, :-1]+mask)
    # Collapse equal chain copies, zero the forced taps, and never include
    # the independent free coordinates in this residual rank calculation.
    def remap(i):
        if i < size:
            return 1 << i
        if i < m.fixed:
            assert (i-size) % 5 < 3
            return 0
        assert i < m.finish
        idx, place = divmod(i-m.fixed, 3*rep)
        return 1 << (size+3*idx+place%3)

    basis = {}
    for row in chain(rows[:b], tail[:, 0]):
        u, v, w = map(remap, map(int, row))
        r = u ^ v ^ w
        while r and r.bit_length() in basis:
            r ^= basis[r.bit_length()]
        if r:
            basis[r.bit_length()] = r
    columns = size+3*chains
    assert len(basis) == columns-1
    # Independently solve the unique nonzero word of the residual system.
    answer = 0
    for j in range(1, columns+1):
        if j not in basis or (basis[j] & answer).bit_count() % 2:
            answer |= 1 << (j-1)
    sol = np.array([(answer >> i) & 1 for i in range(columns)], dtype=np.uint8)
    kernel = np.zeros(m.size, dtype=np.uint8)
    kernel[:size] = sol[:size]
    kernel[m.fixed:m.finish].reshape(chains, rep, 3)[:] = sol[size:].reshape(chains, 1, 3)
    assert not any(syndrome(rows, kernel)) and kernel[m.marker]
    assert kernel.sum() == 299846
    # One independent pair flip per tap block and the four choices of
    # period-three padding are the only discarded degrees of freedom.
    print("residual columns, rank, free pairs, pad, distance",
          columns, len(basis), len(taps), num, int(kernel.sum()))
    return kernel


def constrained_min(e, m):
    start = 2*m.c.unpadded
    taps = e[start:m.fixed].reshape(-1, 5)
    primary = e[:start].sum() + e[m.fixed:m.finish].sum()
    mandatory = taps[:, :3].sum() + (taps[:, 3] ^ taps[:, 4]).sum()
    pad = e[m.finish:].reshape(-1, 3)
    return int(primary + mandatory + min((pad ^ delta).sum() for delta in
        np.array([[0, 0, 0], [1, 1, 0], [1, 0, 1], [0, 1, 1]], dtype=np.uint8)))


def test():
    m, _ = small_layout()
    rows = rows_of(m)
    kernel = check_kernel(m, rows)
    chains = kernel[m.fixed:m.finish].reshape(-1, m.k, 3)
    positions = np.argwhere(chains[:, 0, :])
    assert len(positions) == 18
    # Every dense layer can tolerate eight corruptions. Moving just ten
    # bits of an 18-bit support makes it decode to the opposite word.
    stop = m.t // 10
    assert 2*stop > m.k and m.t-10*stop == 7
    obj = MiniDecoder(2)
    for bit in (0, 1):
        e = np.zeros_like(kernel)
        target = e[m.fixed:m.finish].reshape(-1, m.k, 3)
        for i, j in positions[:10]:
            target[i, :stop, j] = 1
        n = m.c.unpadded
        mark = m.marker
        u, v = np.flatnonzero(kernel[:m.c.base])[::m.c.rep][:2]
        # Hit different variable copies in the two cores, one of the two
        # marked wires, a forced tap, half of a free pair, and padding.
        e[[mark+(1-bit)*n, u+7, n+v+1, 2*n, 2*n+3, m.finish+5, m.finish+20]] = 1
        assert int(e.sum()) == m.t and e[mark] == bit
        for extra in (0, 1):
            e[m.finish+7] = extra
            rhs = syndrome(rows, e)
            heavy = e.copy()
            heavy[2*n:m.fixed].reshape(-1, 5)[:, 3:] ^= 1
            heavy[m.finish:].reshape(-1, 3)[:, [0, 1]] ^= 1
            assert int(heavy.sum()) > m.t and syndrome(rows, heavy) == rhs
            costs = {bit: constrained_min(heavy, m), 1-bit: constrained_min(heavy ^ kernel, m)}
            assert costs == {bit: m.t+extra, 1-bit: 158567+extra}
            log = {}
            got = read_bit(m, rhs, obj, log)
            assert got == (None if extra else bit)
            assert log["erasures"] == 0
            assert set(log["attempts"]) == {(stop, 1-bit, costs[1-bit]),
                                            (m.k-stop, bit, costs[bit])}
            print("answer, received checks, heavy weight, dense votes and minima",
                  got, sum(rhs), int(heavy.sum()), log["attempts"])
    impossible = bytearray(m.size)
    impossible[m.finish] = 1
    failed = {}
    assert read_bit(m, impossible, obj, failed) is None and failed == {"inconsistent": True}


if __name__ == "__main__":
    test()
