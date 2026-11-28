"""Verify the native all-distance coefficient and indistinguishable finite spacer data."""

from fractions import Fraction as F
from itertools import product
from random import Random

from fields_at_a_given_spacer_order import color_series, first_field, normalize_log, shielded_order


BITS = (0, 1)


def centered_fields():
    count = 0
    for ell in range(1, 14):
        for a, b in product(BITS, repeat=2):
            uncoupled = (a,)+(1,)*ell+(b,)+(1,)*ell
            marked = (a,)+(1,)*(ell-1)+(b,)+(1,)*(ell+1)
            baseline, field = [normalize_log(color_series(w, ell+1)) for w in (uncoupled, marked)]
            diff = [v-u for u, v in zip(baseline, field)]
            assert not any(diff[:ell]) and diff[ell] == first_field(ell)*(1-a)*(1-b)
            count += 1
    return count, first_field(13)


def unknown_buffers(rng):
    count = 0
    changed = {True: 0, False: 0}
    for ell in range(2, 9):
        for b, c, selected in product(BITS, repeat=3):
            outside = tuple(rng.randrange(2) for _ in range(7))
            # The probe and its shifted spacer lie outside the rearranged native rows.
            old = outside[:3]+(c,)+(b,)*ell+(c,)+(b,)*ell+outside[3:]
            new = outside[:3]+(c,)+(b,)*(ell-1)+(c,)+(b,)*(ell+1)+outside[3:]
            probe = 1 if selected else None
            raw, other = [color_series(w, ell, probe=probe, demand=probe) for w in (old, new)]
            assert raw[:ell] == other[:ell]
            if b:
                diff = normalize_log(other)[ell]-normalize_log(raw)[ell]
                assert diff == first_field(ell)*(1-c)
            changed[bool(b)] += int(raw[ell] != other[ell])
            count += ell
    return count, changed


def printed_inputs():
    macros = labels = moved = 0
    for ell in (2, 4, 9):
        n, unit = 4, 2*ell
        a = unit*((200000*ell+unit-1)//unit)
        signs = (0, 1, 1)
        left = shielded_order(signs, [None, 0, None, 1], ell-1, a, 190)
        right = shielded_order(signs, [None, 1, None, 0], ell-1, a, 190)
        assert left.ring.total == right.ring.total and left.matchings() == right.matchings()
        stride = 2*(ell+1)
        for block in range(left.pair_blocks, left.blocks):
            start = block*stride
            row_ids = [left.original(start+j) for j in range(stride)]
            new_ids = [right.original(start+j) for j in range(stride)]
            assert sorted(row_ids) == sorted(new_ids)
            moved += row_ids != new_ids
            controls = [i for i in row_ids if i < left.ring.work]
            eq = [i for i in row_ids if i >= left.ring.work]
            assert len(eq) == 2*ell and controls[1] == controls[0]+1
            assert len({(i-left.ring.work)//a for i in eq}) == 1
            if block % 23 == 0:
                ring = left.ring
                assert ring.row(controls[0]) == ring.row(controls[1])
                u, v = ring.row(eq[0])
                assert u < 0 < v and ring.row(eq[-1]) == (u, v)
                labels += 4
            macros += 1
        assert all(len(pairs) == 3*n for pairs in left.matchings())
        assert len(left.ring.row(left.original(left.demand_after))) == 1
    return macros, labels, moved


if __name__ == "__main__":
    print("exact cyclic distance coefficients through distance 13 and its field", centered_fields(), flush=True)
    print("coefficients on hidden or homogeneous native buffers and first changed terms",
          unknown_buffers(Random(43057)), flush=True)
    print("original identical-buffer macros, literal row queries and moved macros", printed_inputs(), flush=True)
