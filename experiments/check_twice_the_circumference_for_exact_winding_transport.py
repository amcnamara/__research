"""Audit the reversal saving, both incoming kernels, native lifts and exact budget."""

from fractions import Fraction as F
from itertools import product
from random import Random
from types import SimpleNamespace

from check_affine_xor_path_evidence import direct_loss
from check_exact_winding_transport import native_model
from check_interval_proposals_for_exact_winding_transport import Tape
from clipped_winding_repairs_on_the_cold_torus import axis_distance
from directed_walls_on_the_cold_torus import PeriodicStrip, lift_columns
from near_double_width_winding_transport import COLD, STRAIGHT, excess
from replica_exchange_on_four_row_winding_records import pinned
from transporting_all_speed_three_winding_records import HEIGHTS, QUOTA, local_menu, local_path
from twice_the_circumference_for_exact_winding_transport import (
    FAST, CompactColdStrip, DoubleWidthEditor, budget_reduction, certified_parent, possible_marks,
    predicted_step, reserved, reserved_decode, reversal_probe, reversible_centers,
)
from straight_walls_on_the_cold_torus import column_defects


def local_checks():
    flips = 0
    for center in HEIGHTS:
        for a in FAST[center]:
            covered = 0
            for g in STRAIGHT:
                fix = reversible_centers((a, center, a), g, 1)
                if not fix:
                    continue
                y, z = center ^ g, center ^ g ^ fix[1]
                assert z in (0, 15)
                assert column_defects(y, 0).bit_count()-column_defects(z, 0).bit_count() == 2
                assert ((a^g)^y).bit_count()-((a^g)^z).bit_count() == 1
                assert column_defects(center^z, 1).bit_count() == 1
                assert (g^center^z).bit_count() == 1 and (a^center^fix[1]).bit_count() == 2
                covered += 1
                flips += 1
            assert covered
    for y in HEIGHTS:
        for x in FAST[y]:
            z = predicted_step(y, x)
            assert z in FAST[x] and z != y
            counts = [0]*16
            for coin in range(65536):
                v = coin if coin < 16 else y if coin < 48 else z
                counts[v] += 1
            assert all(counts[i] == (65489 if i == z else 33 if i == y else 1) for i in range(16))
    assert F(4096, 4093)**900 < 2
    assert (256*F(342, 841)-3)/8 > 12
    assert 256*F(3, 20)-21-F(1, 2700) > 17
    assert F(256, 3)-36 > 34
    assert F(17, 17500)-F(1, 2700)-F(1, 100000) > F(1, 2000)
    assert F(3, 20*17500) > F(1, 120000)
    return flips, 16*65536


def probe_tape(parent, child, label):
    g, parity, start, length, offset = label
    w = len(parent)
    inside = {(start+j) % w for j in range(length)}
    baseline = [y ^ g ^ offset for y in parent]
    marked = possible_marks(baseline, inside, g, parity)
    repairs = [(0, 1, 2, 4, 8).index(baseline[i]^child[i]) for i in marked]
    values = repairs+[child[(start+j) % w] for j in range(length)]
    return values, sum(bool(k) for k in repairs), len(repairs)


def parents():
    rng = Random(8362)
    n = structured = resolved = marks = 0
    for w in (128, 129, 512, 1024, 4096, 8192, 8193):
        words = [pinned(tuple(rng.randrange(16) for _ in range(w))) for _ in range(12)]
        for period, spacing in product((4, 16, 64), (256, 1024, 4096)):
            x = [HEIGHTS[(1-2*((j//(8*period)) % 2))*3*j % 8] for j in range(w)]
            for j in range(2, w, spacing):
                x[j] = 5
            words.append(pinned(x))
        words.extend(tuple(HEIGHTS[(v*(j//3)) % 8] for j in range(w)) for v in (1, 2, 3))
        for x in words:
            for s in (0, 1):
                old = excess(x, s)
                if 2*old <= w or (s == 1 and reserved(x)):
                    continue
                y, label = certified_parent(x, s)
                drop = old-excess(y, 1-s)
                assert axis_distance(x, y) <= 2*w+52 and 120000*drop >= w
                if s == 0:
                    assert not reserved(y)
                if label is None:
                    assert 60*drop >= w
                else:
                    structured += 1
                    values, fixes, seen = probe_tape(y, x, label)
                    resolved += fixes
                    marks += seen
                    child, raw_p = reversal_probe(y, label, Tape(values))
                    assert child == x
                    p = raw_p/(64*w*(w+1))
                    assert 8*2**((w+99999)//100000)*COLD**drop <= p/4
                    g, parity, start, length, offset = label
                    tape = Tape([1, parity, start, length, offset//15, *values, 0], g)
                    mock = SimpleNamespace(width=w, atoms=1 << (4*w-1), partition=(F(1), F(1)))
                    assert DoubleWidthEditor.generic_child(mock, y, 0, tape) == x
                n += 1
    assert structured and resolved and marks > resolved
    return n, structured, resolved, marks


class First:
    def randrange(self, stop):
        return 0

    def sample(self, population, k):
        return list(population)[:k]


def reserved_examples(w, rng, reduction=0):
    m, r = divmod(w, 8)
    labels = []
    for i in range(m):
        steps = 255 if rng.randrange(2) else 0
        labels.append((0, steps))
    x, y = [], []
    for i, label in enumerate(labels):
        table = local_menu(i < (reduction+1)//2)[0]
        x.extend(local_path(*label)[:-1])
        word = rng.choice(table[label])
        y.extend([0]+[(word >> (4*j)) & 15 for j in range(7)])
    tail = (0,)*max(0, r-1)
    x.extend([0]*r)
    y.extend([0]*r)
    x, y = tuple(x), tuple(y)
    assert reserved(x) and reserved_decode(y, {}, tail, reduction) == x
    return x, y


def native_and_partitions():
    rng = Random(20081)
    for s, w in product((0, 1), (3, 8, 19)):
        strip = CompactColdStrip(w, s)
        prior = PeriodicStrip(w, COLD, "target" if s else "trivial")
        assert strip.root_weights == tuple(v << (256*s*w) for v in prior.root_weights)
        for root in range(0, 16, 2):
            for i, v in enumerate(strip.checkpoints[root]):
                n = i*strip.stride
                assert v == tuple(z << (256*s*n) for z in prior.suffix[root][n])
    draws = 0
    for w in (16, 128, 133):
        editor = DoubleWidthEditor(w)
        clauses, model = native_model(w)
        for _ in range(3):
            a, b, native = editor.draw_native(model, rng)
            assert axis_distance(a, b) <= 2*w+52 and direct_loss(clauses, native) == 9*w+excess(b, 1)
            draws += 1
        if w < 128:
            continue
        x, y = reserved_examples(w, rng)
        assert editor.reserved_child(y, First()) == x
        assert editor.incoming(y, 0, First()) == x
        scale = 2*16**max(0, w % 8-1)
        p = scale*editor.partition[0]*COLD**(excess(x, 1)-excess(y, 0))/QUOTA**(w//8)
        assert 0 < p < F(1, 4)
        assert p/scale*COLD**excess(y, 0)*QUOTA**(w//8) == editor.partition[0]*COLD**excess(x, 1)
        full = lift_columns(model, x, rng)
        assert direct_loss(clauses, full) == 9*w+excess(x, 1)
        draws += 1
    return 6, draws


def residual():
    # A reserved edge ends the recursion immediately. An ordinary provisional edge
    # survives iff its child has neither a reserved nor an ordinary incoming match.
    checked = 0
    for n, leaf, success in product(range(8), (False, True), (False, True)):
        terminal_sector = 0 if leaf and success else n % 2
        sector = (terminal_sector+n) % 2
        choices = [1]*n + [0 if leaf else 1]
        if not leaf and success:
            choices.append(1)
        generic = ['generic'+str(i) for i in range(n)]
        if not leaf:
            generic.extend(['last', None] if success else [None])
        seq = iter(generic)
        dummy = SimpleNamespace(width=128, generic_child=lambda *args: next(seq),
                                reserved_child=lambda *args: 'leaf' if success else None)
        got = DoubleWidthEditor.incoming(dummy, 'root', sector, Tape(choices))
        length = n+int(success)
        want = ('generic0' if n else 'leaf' if leaf else 'last') if length % 2 else None
        assert got == want
        checked += 1
    return checked


def strict_radius():
    scale = 1 << 22
    assert F(1, 58)-F(3, scale) > F(1, 60)
    assert F(-9, 20)+F(29, 62)-F(3, scale) > F(1, 60)
    assert F(3, 20*17500)-F(820, 256*scale) > F(1, 150000)
    assert F(17, 17500)-F(1, 2700)-F(1, 100000)-F(1, 4096)-F(820, scale) > 0
    for w in (scale-1, scale, scale+1, 2*scale-1, 2*scale, 3*scale+7, 10**12):
        h = budget_reduction(w)
        assert 2*((h+1)//2) >= h and (h+1)//2 <= (w//8)//4096
    rng = Random(93412)
    for w, h in ((128, 1), (133, 2), (160, 3)):
        x, y = reserved_examples(w, rng, h)
        assert axis_distance(x, y) <= 2*w-h+35
        assert excess(y, 0) <= excess(x, 1)+8*((h+1)//2)
    count = 0
    for w in (512, 4096, 8192):
        for period in (4, 16, 64):
            x = [HEIGHTS[(1-2*((j//(8*period)) % 2))*3*j % 8] for j in range(w)]
            for j in range(2, w, 1024):
                x[j] = 5
            x = pinned(x)
            for h in (1, 2, 3):
                y, label = certified_parent(x, 1, reduction=h)
                assert axis_distance(x, y) <= 2*w-h+52
                if label is not None:
                    choices, _, _ = probe_tape(y, x, label)
                    recovered, p = reversal_probe(y, label, Tape(choices))
                    assert recovered == x and p > 0
                count += 1
    return 7, 3, count


if __name__ == "__main__":
    print("profitable row reversals and direction coins", local_checks(), flush=True)
    print("parents, labelled interiors, recovered flips and possible marks", parents(), flush=True)
    print("reserved and generic residual cases", residual(), flush=True)
    print("exact return trace comparisons and complete native words", native_and_partitions())
    print("strict-radius width bounds, compressed decodes and parent controls", strict_radius())
