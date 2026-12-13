"""Literal Q=4 scale control and padding-axis test. No production claim at Q=4."""
from itertools import product

from named_direction_check_on_the_prescribed_matrix import dimensions
from read_one_integer_from_numbered_syndrome_rows import (
    code, field_triples, moduli, recover_tensor, transform,
)
from regular_three_check_amplification_of_binary_tensor_triples import ExactRegular
from three_sparse_checks_for_affine_prism_disclosure import TernaryLift


def written():
    q = 4
    b = q**6
    enc = list(code(q, 7, 1))
    cells = [x*y*z for x, y, z in product(enc, repeat=3)]
    ones = [j for j, v in enumerate(cells) if v]
    assert cells[0] == 0 and len(ones) == b//8
    rows = [1 << i for i, a in enumerate(cells) if not a]
    rows.extend((1 << i) | (1 << j) for i, j in zip(ones, ones[1:]))
    core = TernaryLift(b, rows, 1 << ones[0], 0)
    layout = ExactRegular(core, field_triples(q))
    seen = dimensions(layout.rows(), layout.marker, layout.size)
    assert seen == (q, layout.k, layout.fixed)
    print('all written rows, marker, source copies, parsed', layout.size, layout.marker,
          core.rep, seen)
    assert dimensions(((0, 1, 2),)*8, 5, 8) is None


def padded():
    for q in (4,):
        d = 2
        f = next(moduli(q))
        enc = list(code(q, f, d))
        # Small transforms just test the zero extension, not a large SAT file.
        old = [1, 0, 0, 2, 0, 2, 2, 3]
        tab = list(transform(old, d, enc))
        extra = recover_tensor(tab, list(code(q, f, d+1)), d+1)
        assert list(extra[k] for k in product(range(d), repeat=3)) == old
        assert all(not v for k, v in extra.items() if d in k)
        print('proper zero extension', q, len(tab), len(extra), f)


if __name__ == '__main__':
    padded()
    written()
