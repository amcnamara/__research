"""Test projected activation, cancellations, and a real regular parity lift."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product
from math import floor

import numpy as np

from check_a_majority_of_misleading_prism_syndrome_layers import rows_of, syndrome
from check_majority_on_uniform_reached_regular_syndromes import entropy_bounds
from check_packets_of_translated_protected_sat_syndromes import as_array, file_from, sign
from near_uniform_protected_syndromes_by_affine_sampling import (
    Field, address, contraction, parameters, symbol,
)
from packets_of_translated_protected_sat_syndromes import Packets, extended_layout
from rechecking_the_cubic_encoder_after_a_tentative_sat_pin import (
    Pigeons, injection_margins, signed_injections,
)
from regular_three_check_amplification_of_binary_tensor_triples import ExactRegular
from three_sparse_checks_for_affine_prism_disclosure import TernaryLift


def cap():
    # Both the radius and the support entropy are evaluated in final units.
    for den in (8, 10, 100, 1000, 10**6):
        eps = F(1, den)
        d, m, q, b = parameters(123, eps)
        inner = F(3, 2)**(d-1)*F(63, 128)**d
        hits = 2*m*inner
        marked = hits/(1+hits)*(1-F(m-1, q))/2
        assert marked >= F(21, 64)
        selected = F(m, 2**d)
        assert selected <= eps/16
        assert 24000*32*q < b and 32*q < b*b
        k = b*b
        # Use a worst-case overhead and no extra core copies in the entropy.
        n = k*b+24000*b*b
        rate = F(1, 8)-selected
        frac = F(floor(k*rate), k)
        h0 = entropy_bounds(F(1, 8))[1]
        assert F(k*b, n)*(entropy_bounds(frac)[0]-F(k.bit_length()+2, k)) >= h0-eps
        assert k*b*marked > F(n, 4)
        print("deficit, d, m, Q, exponent of length, marked fraction, real ceiling",
              str(eps), d, m, q, 12*d, float(marked), float(selected))


def injection_tensor(d, bit):
    # The directly compatible-block model uses one block per pigeon. The
    # proper ternary compiler instead exposes up to two pigeons per record.
    colors = d*(d+1)//2
    groups = [(0, 1)]+[tuple(range(2+i*(colors+1), 2+(i+1)*(colors+1)))
                       for i in range(colors+1)]
    real = set(combinations_with_replacement([bit]+[g[-1] for g in groups[1:]], d))
    fake = set()
    for j in range(d+1):
        for rows in combinations(groups[1:], j):
            for assignment in signed_injections(j):
                names = [1-bit]+[row[v] for row, v in zip(rows, assignment)]
                for extra in combinations_with_replacement(names, d-j):
                    t = tuple(sorted(tuple(names[1:])+extra))
                    assert t not in fake
                    fake.add(t)
    assert not (real & fake)
    masks = [sum(1 << i for i in g) for g in groups]
    inv = {v: (i, x) for i, g in enumerate(groups) for x, v in enumerate(g)}
    for table, polarity in ((real, bit), (fake, 1-bit), (real ^ fake, None)):
        fibers = {}
        for row in table:
            old = set()
            for i in set(row):
                block, color = inv[i]
                assert block not in old
                old.add(block)
                if block:
                    assert (color == colors) == (row in real)
                else:
                    assert i == (bit if row in real else 1-bit)
            active = [inv[i][1] for i in set(row) if inv[i][0] and inv[i][1] < colors]
            assert len(active) == len(set(active))
            for i in set(row):
                at = row.index(i)
                x = row[:at]+row[at+1:]
                fibers[x] = fibers.get(x, 0) ^ (1 << i)
        for block in groups:
            assert sum((i,)*d in table for i in block) % 2 == int(polarity is not None)
        for row in fibers.values():
            assert len({(row & u).bit_count() % 2 for u in masks}) == 1
    return len(inv), real, fake


def active_test():
    for j in range(7):
        injection_margins(j)
    d = 4
    for bit in (0, 1):
        length, true, false = injection_tensor(d, bit)
        field = Field(16384)
        odd = true ^ false
        i = 1-bit
        live = odd
        records = []
        point = []
        for stage in range(d-2):
            r = d-stage
            assert (i,)*r in live or any(i in row for row in live)
            post = next(tuple(sorted(list(t)[:t.index(i)]+list(t)[t.index(i)+1:]))[:r-3]
                        for t in sorted(live) if i in t)
            cols = []
            for j in range(length):
                column = sum(1 << z for z in range(length)
                             if tuple(sorted((i, j, z)+post)) in live)
                if column and column not in cols:
                    cols.append(column)
                if len(cols) == 2:
                    break
            assert len(cols) == 2
            # Use actual encoder rows to keep the active index visible.
            def pick():
                for z, h in product(range(2, 7), range(1, 16)):
                    mask = field.form(z, h, length)
                    if any((c & mask).bit_count() % 2 for c in cols):
                        return z, h, mask
                raise AssertionError("no tested row")
            z, h, mask = pick()
            point.extend((z, h))
            live = contraction(live, mask)
            assert any(i in row for row in live)
            records.append((z, h, len(live)))
        assert len(set(sum(1 << j for j in range(length)
                           if tuple(sorted((x, j))) in live) for x in range(length)) - {0}) >= 2
        point += [2, 1, 2]
        # Shift the last point, if necessary, to get a nonzero field symbol.
        for j in range(2, 10):
            point[-2] = j
            if symbol(field, length, odd, point):
                break
        value = symbol(field, length, odd, point)
        assert value
        # The first coefficient is the original point, so the full output
        # must see the odd direction. Also test linearity at nonzero t.
        z = tuple(point)
        jump = (1,)*len(z)
        for h in (1, 3, 1 << (value.bit_length()-1)):
            for t in (0, 9):
                assert address(field, length, odd, z, jump, 3, t, h) == (
                    address(field, length, true, z, jump, 3, t, h)
                    ^ address(field, length, false, z, jump, 3, t, h))
        print("activation, labels, real, fake, contractions, field value",
              bit, length, len(true), len(false), records, value)
        # A real proper ternary gate with both possible marked signs.
        p = Pigeons(bit, q=d*(2*d+1), copies=0)
        assert p.genuine()[2] == bit
        owners = [{p.owner[abs(x)] for x in row if abs(x) > 5} for row in p.rows]
        assert max(map(len, owners)) == 2
        print("proper ternary variables and clauses", p.n, len(p.rows))


def small_sampling():
    f = Field(4)
    for m in (2, 3, 4):
        pairs = [list(f.sample((u,), (v,), m)) for u, v in product(range(4), repeat=2)]
        for j, k in combinations(range(m), 2):
            assert len({(p[j], p[k]) for p in pairs}) == 16
        seen, ranges = set(), {}
        active_root_losses = 0
        for data in product(range(4), repeat=4):
            out = f.word(1, m, lambda p: data[p[0]])
            assert bytes(out) not in seen
            seen.add(bytes(out))
            assert all(out[i] ^ out[j] == out[k] for i, j, k in f.triples(len(out)))
            assert not any(out[::4])
            mu = F(m*sum(a != 0 for a in data), 4)
            hits = sum(any(data[p[0]] for p in row) for row in pairs)
            assert mu/(1+mu) <= F(hits, 16) <= mu
            weight = F(sum(out), len(out))
            assert F(hits*(4-m+1), 16*8) <= weight <= mu/2
            active_root_losses += hits*4 - 2*sum(out)//4
            hist = ranges.setdefault(mu, [])
            hist.append(sum(out))
        assert len(seen) == 256
        print("length, table count, zeros at active lines, full support range",
              m, len(seen), active_root_losses, (min(ranges[m]), max(ranges[m])))
    constant = f.word(2, 2, lambda _: 1)
    # Using only t=1 would kill the chosen marked vector at every address.
    assert not any(any(constant[i+4:i+8]) for i in range(0, len(constant), 16))
    assert 8*sum(constant) == 3*len(constant)


def pack(bits):
    return int.from_bytes(bytes(sum(t << j for j, t in enumerate(bits[i:i+8]))
                                for i in range(0, len(bits), 8)), "little")


def physical():
    # Complete field compressor in dimension two on F_4. Here the source
    # kernel direction is the constant symbol one. A singleton is short.
    f = Field(4)
    k = f.word(2, 2, lambda _: 1)
    b = len(k)
    assert b == 4096 and sum(k) == 1536
    positions = [i for i, flag in enumerate(k) if flag]
    checks = [1 << i for i, flag in enumerate(k) if not flag]
    checks += [(1 << i) | (1 << j) for i, j in zip(positions, positions[1:])]
    assert len(checks) == b-1
    prototype = ExactRegular(TernaryLift(b, checks, 1 << positions[0], 0), f.triples(b))
    layout = extended_layout(prototype, 512, F(3, 8))
    rows = rows_of(layout)
    odd = as_array(layout.lift(pack(k)))
    assert not any(syndrome(rows, odd)) and odd[layout.marker]
    assert int(odd.sum()) > 2*layout.t
    print("actual ternary file", layout.size, layout.t, int(odd.sum()), layout.groups)
    seed = np.random.default_rng(154).integers(2, size=layout.size, dtype=np.uint8)
    file = file_from(seed, rows)
    for tag in (0, 1):
        short = f.word(2, 2, lambda p: int(p == (0, 1-tag)))
        assert sum(short) == 216 and short[positions[0]] == tag
        msg = pack(short)
        rhs = [i for i, h in enumerate(checks) if (h & msg).bit_count() & 1]
        packet = Packets(layout, rhs, F(2, 25), F(0))
        assert packet.bits == 872448
        rank = sum(((i*1009+tag) % 65536) << (i*packet.block_bits) for i in range(b))
        idle, active = map(as_array, packet.pair(rank))
        shift = as_array(packet.mask(rank))
        witness = as_array(layout.lift(msg))
        transmitted = witness ^ shift
        assert not np.array_equal(idle, active)
        assert np.array_equal(as_array(syndrome(rows, shift)), idle)
        assert np.array_equal(as_array(syndrome(rows, transmitted)), active)
        assert transmitted[layout.marker] == tag and not shift[layout.marker]
        assert int(transmitted.sum()) <= packet.real_bound <= layout.t
        assert int((transmitted ^ odd).sum()) > layout.t
        for h in (0, 1):
            signed = file.copy()
            signed[layout.marker] ^= h
            character = sign(as_array(packet.announced), seed)
            assert sign(shift, signed) ^ sign(transmitted, signed) ^ character == tag*h
        print("announced, shifted signs, known, active, cap, rank", len(rhs), tag,
              int(shift.sum()), int(transmitted.sum()), packet.real_bound, packet.bits)


if __name__ == "__main__":
    cap()
    active_test()
    small_sampling()
    physical()
