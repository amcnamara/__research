"""Verify disjoint parent menus, complete field capacities and lifted native outputs."""

from fractions import Fraction as F
from random import Random
from itertools import product

from check_affine_xor_path_evidence import direct_loss
from check_exact_winding_transport import native_model
from clipped_winding_repairs_on_the_cold_torus import axis_distance, strip_atom
from directed_walls_on_the_cold_torus import lift_columns
from near_double_width_winding_transport import COLD, excess
from straight_walls_on_the_cold_torus import column_defects
from transporting_all_speed_three_winding_records import (
    HEIGHTS, QUOTA, SpeedThreeEditor, candidate_parents, compressed_count, decode_source,
    exception_height, exception_parent, exception_positions, local_menu, local_path, regular,
)


def unpack(word):
    return (0, *tuple((word >> (4*j)) & 15 for j in range(7)), 0)


def checked_menus():
    inspected = 0
    observed = []
    for compressed in (False, True):
        parents, owner, stats = local_menu(compressed)
        observed.append(stats)
        assert len(parents) == 2048 and len(owner) == 2048*QUOTA
        for path_label, candidates in parents.items():
            x = local_path(*path_label)
            for key in candidates:
                y = unpack(key)
                assert owner[key] == path_label
                e = sum(column_defects(a, 0).bit_count()+(a^b).bit_count() for a, b in zip(y, y[1:]))
                d = sum(column_defects(a^u, 1).bit_count()+(a^b^u^v).bit_count()
                        for a, b, u, v in zip(y, y[1:], x, x[1:]))
                assert e <= (32 if compressed else 24) and d <= (12 if compressed else 16)
                inspected += 1
    assert observed == [(520704, 80888, 15, 495), (744224, 218848, 190, 570)]
    assert F(2049, 2048)**2048*2**11 < 2**16
    assert (1+COLD)**32000 < 2 and 2**14 < QUOTA**5
    assert (F(1, 1000)+F(1, 128)+F(8, 2048)+256*(F(18, 2048)+F(8, 4096))
            - F(2047, 2048)*F(14, 5) < -F(1, 32))
    assert F(1, 1000)+F(1, 128)+F(2048, 800)-F(14, 5) < -F(1, 5)
    return inspected, observed


def assigned_pair(m, rng, bad=()):
    while True:
        start = root = rng.choice([i for i, h in enumerate(HEIGHTS) if not h & 1])
        labels = []
        for _ in range(m):
            steps = rng.randrange(256)
            labels.append((start, steps))
            start = (start+3*(2*steps.bit_count()-8)) % 8
        if start == root:
            break
    paths = [list(local_path(*label)) for label in labels]
    for i in bad:
        paths[i][3] = 5
        if i and i-1 in bad:
            paths[i][0] = paths[i-1][-1] = 10
    x, y = [], []
    for i, label in enumerate(labels):
        x.extend(paths[i][:-1])
        if i in bad:
            y.extend(exception_parent(paths[i])[:-1])
        else:
            key = rng.choice(local_menu(i < compressed_count(m, len(bad)))[0][label])
            y.extend(unpack(key)[:-1])
    return tuple(x), tuple(y)


class First(Random):
    def randrange(self, stop):
        return 0


class Last(Random):
    def randrange(self, stop):
        return stop-1


def whole_words():
    rng = Random(890102)
    pairs = native = 0
    for m in (1, 2, 3, 16, 799, 800, 801):
        w = 8*m
        for _ in range(5):
            x, y = assigned_pair(m, rng)
            assert regular(x) and decode_source(y) == x
            assert excess(x, 1) == 3*w and excess(y, 0) <= 3*w+8*(m//800)
            assert axis_distance(y, x) <= 2*w-4*(m//800)
            pairs += 1
        if m > 3:
            continue
        editor = SpeedThreeEditor(w)
        clauses, model = native_model(w)
        for _ in range(8):
            x, y = assigned_pair(m, rng)
            p = editor.chance(y, x, 0)
            assert 0 < p < 1 and p*strip_atom(editor.source, y)*QUOTA**m == strip_atom(editor.target, x)
            assert editor.edit(y, First()) == x
            assert not regular(editor.edit(x, Last()))
            native_word = lift_columns(model, x, rng)
            assert direct_loss(clauses, native_word) == 12*w
            a, b, native_word = editor.draw_native(model, rng)
            assert axis_distance(a, b) <= 2*w and direct_loss(clauses, native_word) == 9*w+excess(b, 1)
            native += 2
    return pairs, native


def exceptions():
    for a, b in product(range(16), repeat=2):
        h = exception_height(a, b)
        d = (a^h).bit_count()+(b^h).bit_count()
        v = column_defects(a, 1).bit_count()
        assert v+7+d <= 14 and 14-(v-1)+d <= 18
    witness = tuple(int(z, 16) for z in "50e38f1c7")
    assert not candidate_parents(witness, 29, 16) and candidate_parents(witness, 30, 16)
    count = 0
    for m, bad in ((2048, (0,)), (4096, (0, 1)), (8193, (0, 1, 234, 345))):
        x, y = assigned_pair(m, Random(800+m), bad)
        ends = {i: (x[8*i], x[(8*i+8) % len(x)]) for i in bad}
        assert exception_positions(x) == list(bad) and decode_source(y, ends) == x
        assert excess(y, 0)-excess(x, 1) <= 18*len(bad)+8*compressed_count(m, len(bad))
        assert axis_distance(y, x) <= 16*m-2*(m//4096)
        count += 1
    return 256, count


if __name__ == "__main__":
    print("verified disjoint local parents and candidate counts", checked_menus(), flush=True)
    print("global block decodes and lifted native words", whole_words())
    print("exceptional endpoint bounds and growing decodes", exceptions())
