"""Check both label-change certificates on the signed fourth-bit comparison.

The fixed finite search compiles a small C++ helper and uses about 1 GB
during the largest elimination. The helper only proposes certificates.
Both checks below use all tangent coordinates, prior to compression.
"""

import gc
import subprocess
import sys
from collections import Counter
from functools import cache, reduce
from operator import xor
from pathlib import Path
from tempfile import TemporaryDirectory

from checking_the_measured_pfaffian_tangent_spaces import (
    allrows,
    minor_table,
    subspaces,
)
from reading_measured_bits_from_pfaffian_tangents import (
    CYCLE4,
    TREE4,
    answer,
    basis,
    four_data,
    signed4,
    tours,
)


def data(H, S, C):
    co, k, _ = allrows(H, S, C)
    U, pairs = minor_table(H, S, C)
    W = Counter()
    offset = 0
    for i, b in enumerate(subspaces(pairs, k, False)):
        for a, v in U.items():
            if a >> (2 * i) & 3 == 2:
                continue
            u = sum(((y & v).bit_count() & 1) << j for j, y in enumerate(b))
            if u:
                W[a + (1 << (2 * i))] ^= u << offset
        offset += len(b)
    return co, k, W, offset


def pivots(H, S, C):
    co, k, W, d = data(H, S, C)
    q = 1 + len(tours(H))
    table = Counter()
    for a in set(W) | set(co):
        X = co.get(a, 0)
        v = W.get(a, 0)
        for i in range(k):
            if (a >> (2 * i)) & 3 != 1:
                X |= v << (q + d * i)
        table[a] = X
    return table, W, q, k, d


def propose(program, base, W, k, coords, keep_cubes):
    # Within each block retain only a full-rank projection onto coordinates.
    n = len(coords)
    X = {
        a: sum(((v >> r) & 1) << j for j, r in enumerate(coords)) for a, v in W.items()
    }
    D = {}
    for a, v in X.items():
        for j in range(k):
            if a >> (2 * j) & 3 != 1:
                continue
            for i in range(k):
                if i == j or (not keep_cubes and a >> (2 * i) & 3 == 2):
                    continue
                y = a + (1 << (2 * i)) - (1 << (2 * j))
                D.setdefault(y, []).append((i * k + j, v))
    for a in base:
        D.setdefault(a, [])
        for i in range(k):
            if a >> (2 * i) & 3 != 1:
                D[a].append((i * k + i, X.get(a, 0)))

    def wt(a):
        return len(D[a]), sum(v.bit_count() for _, v in D[a]), a

    assert sys.byteorder == "little" and n == 540 and k == 13
    print("cubes", keep_cubes, "rows", len(D), flush=True)
    with (program.parent / "matrix").open("w+b") as f:

        def field(x):
            f.write(x.to_bytes(4, "little"))

        for t in (len(D), n, k, 5):
            field(t)
        for a in sorted(D, key=wt):
            for t in (a, base.get(a, 0) & 31, len(D[a])):
                field(t)
            for pos, y in D[a]:
                field(pos)
                f.write(y.to_bytes(72, "little"))
        f.seek(0)
        words = subprocess.check_output([program], stdin=f, text=True).splitlines()
    assert words[0] == ("obstruction" if keep_cubes else "identity")
    return list(map(int, words[1:]))


def check_obstruction(base, W, k, witness):
    f = set(witness)
    assert len(f) == 32472
    # This verifies nominal, marked and all diagonal columns.
    assert reduce(xor, (base.get(a, 0) for a in f)) == 16
    for i in range(k):
        for j in range(k):
            if i == j:
                continue
            # z_i partial_j moves exactly one unit from a degree-one site.
            v = reduce(
                xor,
                (
                    v
                    for a, v in W.items()
                    if a >> (2 * j) & 3 == 1
                    and a + (1 << (2 * i)) - (1 << (2 * j)) in f
                ),
                0,
            )
            assert v == 0
    cubic = sum(any(a >> (2 * i) & 3 == 3 for i in range(k)) for a in f)
    print("obstruction", len(f), "including cubes", cubic, flush=True)
    assert cubic == 20344


def check_identity(base, W, k, coords, words):
    y = sum(t << (64 * i) for i, t in enumerate(words))
    assert y & 30 == 16
    b = y & 1
    defects = Counter()
    weight = Counter()
    for a in base:
        defects[a] = (base[a] >> 4 & 1) ^ (b & base[a])
    for i in range(k):
        for j in range(k):
            col = y >> (5 + len(coords) * (i * k + j))
            u = sum((col >> t & 1) << h for t, h in enumerate(coords))
            weight[i, j] = u.bit_count()
            for a, v in W.items():
                if (u & v).bit_count() % 2 == 0:
                    continue
                if i == j:
                    if a >> (2 * i) & 3 != 1:
                        defects[a] ^= 1
                elif a >> (2 * j) & 3 == 1:
                    defects[a + (1 << (2 * i)) - (1 << (2 * j))] ^= 1
    # Every coefficient left over must have a cubed label.
    assert all(
        sum(a >> (2 * i) & 3 == 3 for i in range(k)) == 1
        for a, v in defects.items()
        if v
    )
    profile = (
        sum(weight.values()),
        sum(x > 0 for x in weight.values()),
        sum(defects.values()),
    )
    print("projected identity", profile, "bit", b, flush=True)
    assert profile == (6890, 125, 8139)
    return b


@cache
def fourth(H):
    base, W, q, k, _ = pivots(H, TREE4, CYCLE4)
    assert q == 5
    Q = {}
    for v in W.values():
        basis(Q, v)
    coords = sorted(Q)
    with TemporaryDirectory() as tmp:
        program = Path(tmp) / "generator"
        source = Path(__file__).with_name("elim_pfaffian_label_derivatives.cpp")
        subprocess.run(
            ["c++", "-std=c++20", "-O3", str(source), "-o", str(program)], check=True
        )
        check_obstruction(base, W, k, propose(program, base, W, k, coords, True))
        return check_identity(
            base, W, k, coords, propose(program, base, W, k, coords, False)
        )


def measured(H, q):
    b = fourth(H)
    sign = answer(four_data(H)[0], 4, q & 7)
    return sign * (-1) ** (b & (q >> 3))


if __name__ == "__main__":
    for mask in (8, 9):
        gc.disable()
        try:
            signed4(mask, extra=measured)
        finally:
            gc.enable()
            gc.collect()
