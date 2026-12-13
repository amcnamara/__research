"""A translation schedule reserving the specified selection weight.

The original reduced field file uses a different padding convention. Check
that exact control, then a separate file with k=B^2 and real parity helpers.
"""
from fractions import Fraction as F
from itertools import chain, product
from math import comb

import numpy as np

from packets_of_translated_protected_sat_syndromes import Packets, extended_layout, unrank
from regular_three_check_amplification_of_binary_tensor_triples import ExactRegular
from three_sparse_checks_for_affine_prism_disclosure import TernaryLift


def printed(layout):
    dtype = np.int32 if layout.size < (1 << 31) else np.int64
    rows = np.fromiter(chain.from_iterable(layout.rows()), dtype=dtype).reshape((-1, 3))
    assert rows.shape == (layout.size, 3)
    a, b, c = rows.T
    assert not (np.any(a == b) or np.any(b == c) or np.any(a == c))
    assert rows.min() == 0 and rows.max() == layout.size-1
    assert np.all(np.bincount(rows.ravel()) == 3)
    return rows


def times(rows, word):
    a, b, c = rows.T
    return word[a] ^ word[b] ^ word[c]


class Translations:
    """Public entry. The nonzero announcement is given on the original dense checks."""

    def __init__(self, layout, rows, target, ceiling, *, per_block=None):
        c = layout.c
        self.M = rows
        self.size = layout.size
        if not isinstance(ceiling, F) or not 0 <= ceiling <= F(1, 8):
            raise ValueError('provide a rational ceiling')
        check_count = len(c.core)-c.unpadded+c.size
        self.sigma = np.zeros(layout.size, dtype=np.uint8)
        for j in target:
            if not 0 <= j < check_count:
                raise ValueError('outside dense checks')
            self.sigma[j] = self.sigma[j+len(c.core)] = 1
        if not any(self.sigma):
            raise ValueError('zero target')
        b, k, r = c.size, layout.k, c.rep
        K = k+2*r
        self.b, self.K = b, K
        w = int(K*(F(1, 8)-ceiling)) if per_block is None else per_block
        if not isinstance(w, int) or w < 0 or 2*w >= K:
            raise ValueError('a schedule block may not be half full')
        self.limit = b*w+(K-2*w)*int(b*ceiling)+2*c.aux
        if self.limit > layout.t:
            raise ValueError('shift too heavy for the promised selection')
        self.w = w
        self.bits = comb(K, w).bit_length()-1
        self.where = np.empty((b, K), dtype=rows.dtype)
        core = np.arange(b*r).reshape(b, r)
        self.where[:, :r] = core
        self.where[:, r:2*r] = core+c.unpadded
        layer = np.arange(k)
        for i, group in enumerate(layout.triples):
            for j, pos in enumerate(group):
                self.where[pos, 2*r:] = layout.fixed+3*(k*i+layer)+j
        for i, pos in enumerate(layout.omitted):
            self.where[pos, 2*r:] = layout.finish+k*i+layer
        ids = self.where.ravel()
        if ids.min() < 0 or ids.max() >= layout.size-2:
            raise ValueError('preserve two pad coordinates')
        assert not np.any(ids == layout.marker) and np.max(np.bincount(ids)) == 1

    def mask(self, ranks):
        """Split a uniform string into b independent words of self.bits bits."""
        if len(ranks) != self.b:
            raise ValueError('one rank per coordinate')
        out = np.zeros(self.size, dtype=np.uint8)
        table = {}
        for i, rank in enumerate(ranks):
            if rank not in table:
                table[rank] = np.array([self.K-a for a in unrank(self.K, self.w, rank)],
                                       dtype=self.M.dtype)
            out[self.where[i, table[rank]]] = 1
        return out

    def pair(self, ranks):
        addr = times(self.M, self.mask(ranks))
        return addr, addr ^ self.sigma


def direct_field(which, reduced):
    # m=2 and W constant one or the indicator of one point of F4^2.
    data = lambda p: int(which is None or p == (0, 1-which))
    directions = [(0, 1)] if reduced else list(product(range(4), repeat=2))
    points = [0, 2] if reduced else range(4)
    word = []
    for p, v in product(product(range(4), repeat=2), directions):
        a = data(p)
        b = data((p[0] ^ v[0], p[1] ^ v[1]))
        for x in points:
            # Multiplication by a binary field symbol b.
            word.extend(((a ^ (x*b)) & h).bit_count() % 2 for h in range(4))
    return np.array(word, dtype=np.uint8)


def packed(w):
    return int.from_bytes(np.packbits(w, bitorder='little'), 'little')


def fixture(reduced):
    odd = direct_field(None, reduced)
    b = len(odd)
    live = np.nonzero(odd)[0].tolist()
    checks = [1 << i for i, bit in enumerate(odd) if not bit]
    checks += [(1 << i) | (1 << j) for i, j in zip(live, live[1:])]
    if reduced:
        # Same kernel, with genuinely nonzero running parities in both comparisons.
        for i in range(b-len(live), b-len(live)+16):
            checks[i] ^= checks[i+2]
    assert len(checks) == b-1
    core = TernaryLift(b, checks, 1 << live[0], 0)
    layout = ExactRegular(core, ((i+1, i+2, i+3) for i in range(0, b, 4)))
    default = layout.k
    if reduced:
        layout.k = b*b
        layout.finish = layout.fixed+3*len(layout.triples)*layout.k
        layout.size = b*layout.k+8*layout.fixed
        layout.t = layout.size//8
        assert layout.size-layout.finish == b*layout.k//4+7*layout.fixed
    else:
        layout = extended_layout(layout, 512, F(3, 8))
    assert layout.omitted == list(range(0, b, 4))
    print('B, default and used layers, A, R, G, D, N', b, default, layout.k,
          core.aux, core.rep, layout.groups, layout.fixed, layout.size)
    return layout, checks, odd


def weight_kernel(layout, rows, odd):
    n, finish = layout.size, layout.finish
    lifted = np.frombuffer(layout.lift(packed(odd)), dtype=np.uint8)
    assert lifted[layout.marker] and not np.any(times(rows, lifted))
    cap = int(lifted.sum())
    assert cap > 2*layout.t
    # Compare two distinct singletons in the same free pair, on original rows.
    free = 2*layout.c.unpadded+3
    tiny = np.zeros(n, dtype=np.uint8)
    tiny[free] = tiny[free+1] = 1
    assert not np.any(times(rows, tiny))
    assert n-finish >= 3 and (n-finish) % 3 == 0
    # All nonzero period-three differences violate the reserved end bits.
    for pat in ((0, 1, 1), (1, 0, 1), (1, 1, 0)):
        pad = np.zeros(n, dtype=np.uint8)
        pad[finish:].reshape(-1, 3)[:] = pat
        assert not np.any(times(rows, pad)) and np.any(pad[-2:])
    print('Marked versus twice delay, pad length', cap, 2*layout.t, n-finish)
    return lifted


def tag_checks(reduced, layout, rows, checks, marked, tag, old):
    b = layout.c.size
    target = direct_field(tag, reduced)
    msg = packed(target)
    rhs = [i for i, row in enumerate(checks) if (msg & row).bit_count() % 2]
    rate = F(int(target.sum()), b)
    packet = Translations(layout, rows, rhs, rate, per_block=43 if old else None)
    legacy = F(2, 25) if old else F(1, 8)-rate
    try:
        previous = Packets(layout, rhs, legacy, F(0))
    except ValueError as error:
        assert reduced and str(error) == 'the simultaneous weight cap is exceeded'
    else:
        assert not reduced and previous.r == packet.w
        assert previous.bits == b*packet.bits
        assert np.array_equal(np.frombuffer(previous.mask(0), dtype=np.uint8),
                              packet.mask([0]*b))
    # Two public, distinct ranks per test, using all slots on alternating blocks.
    levels = (0, 1, (1 << packet.bits)-1, 1 << (packet.bits-1))
    tests = [tuple(levels[(i+j) % 4] for i in range(b)) for j in (0, 1)]
    requests = [(packet.mask(z), *packet.pair(z)) for z in tests]
    assert len({np.packbits(v).tobytes() for a, x, y in requests for v in (x, y)}) == 4

    # Only the verifier below sees a real answer and the odd kernel lift.
    witness = np.frombuffer(layout.lift(msg), dtype=np.uint8)
    assert np.array_equal(times(rows, witness), packet.sigma)
    assert witness[layout.marker] == tag
    assert np.all(witness[packet.where] == target[:, None])
    running = int(witness.sum())-packet.K*int(target.sum())
    assert 0 <= running <= 2*layout.c.aux
    if reduced:
        assert running == (4, 8)[tag] and packet.b*packet.bits == 831872
        assert 21*packet.K*packet.b > 64*(2*layout.t)
    else:
        assert packet.b*packet.bits == (872448 if old else 811008)
        assert 21*packet.K*packet.b <= 64*(2*layout.t)
    real = packet.limit-2*layout.c.aux+running
    long = witness ^ marked
    assert long[layout.marker] == 1-tag and int(long.sum()) > layout.t
    rng = np.random.default_rng(154)
    seed = rng.integers(2, size=layout.size, dtype=np.uint8)
    output = np.zeros_like(seed)
    for column in rows.T:
        np.bitwise_xor.at(output, column, seed)
    parity = lambda x, y: int((x & y).sum()) % 2
    for a, x, y in requests:
        assert a[layout.marker] == 0 and not np.any(a[-2:])
        assert int(a.sum()) == packet.w*b and np.all(a[packet.where].sum(axis=1) == packet.w)
        transmitted = a ^ witness
        assert int(transmitted.sum()) == real <= packet.limit <= layout.t
        assert np.array_equal(times(rows, a), x)
        assert np.array_equal(times(rows, transmitted), y)
        assert np.array_equal(times(rows, a ^ long), y)
        for h in (0, 1):
            printed_file = output.copy()
            printed_file[layout.marker] ^= h
            correction = parity(printed_file, long) ^ (h*int(long[layout.marker]))
            assert correction == parity(seed, packet.sigma)
            assert parity(a, printed_file) ^ parity(transmitted, printed_file) ^ correction == tag*h
    print('Sign, K, shift/slot, rank bits, known, actual, cap, helpers',
          tag, packet.K, packet.w, packet.bits*b, packet.w*b, real, packet.limit, running)


def main():
    for reduced in (False, True):
        layout, checks, odd = fixture(reduced)
        rows = printed(layout)
        marked = weight_kernel(layout, rows, odd)
        for tag in (0, 1):
            for old in ([False] if reduced else [True, False]):
                tag_checks(reduced, layout, rows, checks, marked, tag, old)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run with assertions enabled')
    main()
